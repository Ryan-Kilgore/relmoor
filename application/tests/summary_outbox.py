"""Qualify publication on the leased worker, including reversed commits and restart."""
from runtime_cluster import PG, require, wait_until
from sql_session import Session


def check_publication(f):
    cli = [PG / 'psql', '-XAtq', '-v', 'ON_ERROR_STOP=1', '-U', 'core3_admin',
           '-h', f.state / 's', '-d', 'postgres']
    f.worker()
    f.psql("""WITH added AS (
        INSERT INTO harness.app_session(id,owner,workspace,open_request,model,capabilities)
        SELECT md5(n::text)::uuid,'o','w',n::text,'m',1 FROM generate_series(1,140) n RETURNING id
    ) INSERT INTO harness.app_v2_session(session,owner,workspace,summary_revision)
      SELECT id,md5('o')::uuid,md5('w')::uuid,harness._app_v2_queue_summary(id) FROM added""")
    wait_until(lambda: f.psql('SELECT count(*) FROM harness.app_v2_summary_publication') == '140')
    source = 'harness.app_v2_session'
    published = 'harness.app_v2_summary_publication'
    lock = 'pg_advisory_xact_lock(4859972357858808::bigint)'

    def update(n):
        return (f"UPDATE {source} SET total_tool_calls=total_tool_calls+1, "
                f"summary_revision=harness._app_v2_queue_summary(session) WHERE session=md5('{n}')::uuid RETURNING session;")

    def revision(n):
        return int(f.psql(f"SELECT revision FROM {published} WHERE session=md5('{n}')::uuid"))

    with Session(cli) as a, Session(cli) as writer:
        prior = revision(1)
        a.execute('BEGIN; ' + update(1))
        b_prior = revision(2)
        writer.execute(update(2))
        wait_until(lambda: revision(2) > b_prior)
        high = revision(2)
        require(revision(1) == prior, 'published an uncommitted source change')
        a.execute('COMMIT; SELECT 1;')
        wait_until(lambda: revision(1) > high)
        high = revision(1)
        a.execute('BEGIN; ' + update(1))
        a.execute('ROLLBACK; SELECT 1;')
        require(revision(1) == high, 'rolled-back writer published a position')
        # A publisher can die after deleting the queue rows, before COMMIT.
        # Pin its transaction while a different source transaction commits.
        a.execute('BEGIN; SELECT ' + lock + ';')
        writer.execute(update(1))
        require(a.execute('SELECT harness._app_v2_publish_summaries();') == '1', 'failed to claim pending publication')
        require(revision(1) == high, 'publisher exposed positions before commit')
        a.execute('ROLLBACK; SELECT 1;')
        wait_until(lambda: revision(1) > high)

        # Inline publication may take its own uncommitted rows, but must
        # leave another writer's committed work for the ambient publisher.
        a.execute('BEGIN; SELECT ' + lock + ';')
        writer.execute(update(2))
        a.execute(update(1))
        require(a.execute('SELECT harness._app_v2_publish_summaries(pg_current_xact_id());') == '1',
                'writer-specific publication did not consume only its own row')
        require(a.execute("SELECT session = md5('2')::uuid FROM harness.app_v2_summary_outbox;") == 't',
                "writer-specific publication consumed another writer's row")
        a.execute('COMMIT; SELECT 1;')
        wait_until(lambda: revision(2) > revision(1))

    # Without the optional publisher, the leased actor takes over. Its wake
    # generation must cover commits concurrent with the publisher's exit.
    publisher = int(f.psql("SELECT pid FROM pg_stat_activity WHERE backend_type='harness summary publisher'"))
    require(f.psql(f'SELECT pg_terminate_backend({publisher},5000)') == 't', 'publisher did not exit')
    prior = revision(1)
    f.psql(update(1))
    wait_until(lambda: revision(1) > prior)

    # The lost wake and unpublished outbox survive restarting the postmaster.
    with Session(cli) as holder:
        holder.execute('BEGIN; SELECT ' + lock + ';')
        high = revision(2)
        f.psql(update(2))
        require(revision(2) == high, 'hot writer advanced the public cursor')
        f.restart()
    wait_until(lambda: revision(2) > high)
    require(f.psql('SELECT count(*) FROM harness.app_v2_summary_outbox') == '0', 'published rows retained in outbox')
    print('PASS: 140 sessions, bounded batches, reversed commits, writer/publisher rollback and restart catch-up', flush=True)
