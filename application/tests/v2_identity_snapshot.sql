-- Run as superuser on a fresh disposable fixture DB with a live leased worker.
-- Use a fresh database per worker mode. No secret is inspected.
\set ON_ERROR_STOP on
CREATE TEMP TABLE harness_fixture_namespace(x integer);
CREATE FUNCTION pg_temp.harness_verifier_stamp(uuid) RETURNS bigint
AS 'harness', 'harness_app_v2_fixture_verifier' LANGUAGE C STRICT;

CREATE FUNCTION pg_temp.await_verifier(id uuid, prior bigint) RETURNS bigint
LANGUAGE plpgsql AS $$
DECLARE stamp bigint;
BEGIN
    FOR i IN 1..80 LOOP
        stamp := pg_temp.harness_verifier_stamp(id);
        IF stamp > prior THEN RETURN stamp; END IF;
        PERFORM pg_sleep(0.025);
    END LOOP;
    RAISE EXCEPTION 'no fresh verifier publication for % after stamp %', id, prior;
END
$$;

CREATE FUNCTION pg_temp.expect_stamp(id uuid, expected bigint) RETURNS void
LANGUAGE plpgsql AS $$
DECLARE actual bigint := pg_temp.harness_verifier_stamp(id);
BEGIN
    IF actual IS DISTINCT FROM expected THEN
        RAISE EXCEPTION 'verifier % published stamp %, expected %', id, actual, expected;
    END IF;
END
$$;

SELECT gen_random_uuid() AS owner, gen_random_uuid() AS workspace, gen_random_uuid() AS runner,
       gen_random_uuid() AS observer, gen_random_uuid() AS client_binding,
       gen_random_uuid() AS runner_binding \gset
BEGIN;
SELECT harness.app_v2_add_observer(:'observer', 1,
    decode('3b6a27bcceb6a42d62a3a8d02a6f0d73653215771de243a63ac048a18b59da29', 'hex'));
SELECT harness.app_v2_put_binding(:'runner_binding', 1, :'owner', :'workspace', 2, 'workspace',
    decode('3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c', 'hex'),
    :'runner', 1, :'observer', 1, NULL, ARRAY['read_file'], ARRAY[1]);
SELECT harness.app_v2_put_binding(:'client_binding', 1, :'owner', :'workspace', 1, 'workspace',
    decode('fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025', 'hex'),
    NULL, NULL, NULL, NULL, NULL, ARRAY[]::text[], ARRAY[]::integer[]);
COMMIT;
SELECT pg_temp.await_verifier(:'runner_binding', 0) AS initial \gset
SELECT pg_temp.expect_stamp(:'client_binding', :'initial');

-- Unrelated row locks do not withdraw clean verifier authority.
BEGIN;
SELECT singleton FROM harness.app_config FOR UPDATE;
SELECT pg_temp.expect_stamp(:'runner_binding', :'initial');
ROLLBACK;

-- Invalidation must be visible before COMMIT/ABORT, and must stay invalid
-- while the operator holds the rebuild key, including after a real SQL wait.
BEGIN;
SELECT harness.app_v2_revoke_observer(:'observer', 1);
SELECT pg_temp.expect_stamp(:'runner_binding', 0);
SELECT pg_temp.expect_stamp(:'client_binding', 0);
SELECT pg_sleep(0.10);
SELECT pg_temp.expect_stamp(:'runner_binding', 0);
ROLLBACK;
SELECT pg_temp.await_verifier(:'runner_binding', :'initial') AS after_abort \gset
SELECT pg_temp.expect_stamp(:'client_binding', :'after_abort');

-- Savepoint abort also withdraws the old stamp permanently. The committed
-- binding may return with a new stamp while the outer transaction stays open.
BEGIN;
SAVEPOINT mutation;
SELECT harness.app_v2_revoke_observer(:'observer', 1);
SELECT pg_temp.expect_stamp(:'runner_binding', 0);
ROLLBACK TO SAVEPOINT mutation;
SELECT pg_temp.await_verifier(:'runner_binding', :'after_abort') AS after_savepoint \gset
COMMIT;

BEGIN;
SELECT harness.app_v2_revoke_observer(:'observer', 1);
SELECT pg_temp.expect_stamp(:'runner_binding', 0);
COMMIT;
SELECT pg_temp.await_verifier(:'client_binding', :'after_savepoint') AS after_commit \gset
SELECT pg_temp.expect_stamp(:'runner_binding', 0);

BEGIN;
SELECT harness.app_v2_revoke_binding(:'runner_binding', 1);
SELECT harness.app_v2_revoke_binding(:'client_binding', 1);
COMMIT;
