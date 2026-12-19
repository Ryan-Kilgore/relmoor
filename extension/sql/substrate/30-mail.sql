CREATE TABLE harness.mailbox (
    id bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    capacity bigint NOT NULL CHECK (capacity >= 0),
    reserve bigint NOT NULL CHECK (reserve BETWEEN 0 AND capacity),
    work_count bigint NOT NULL DEFAULT 0 CHECK (work_count BETWEEN 0 AND capacity - reserve),
    cancel_count bigint NOT NULL DEFAULT 0 CHECK (cancel_count BETWEEN 0 AND reserve)
);

CREATE TABLE harness.mail_queue (
    mailbox bigint NOT NULL REFERENCES harness.mailbox(id),
    position bigint GENERATED ALWAYS AS IDENTITY,
    kind text NOT NULL CHECK (kind IN ('work', 'cancel')),
    work_id numeric NOT NULL CHECK (work_id >= 0 AND work_id = trunc(work_id)),
    PRIMARY KEY (mailbox, position)
);
CREATE UNIQUE INDEX mail_pending_work ON harness.mail_queue (mailbox, work_id) WHERE kind = 'work';

CREATE TABLE harness.mail_terminal (
    mailbox bigint NOT NULL REFERENCES harness.mailbox(id),
    work_id numeric NOT NULL CHECK (work_id >= 0 AND work_id = trunc(work_id)),
    position bigint GENERATED ALWAYS AS IDENTITY,
    disposition text NOT NULL CHECK (disposition IN ('processed', 'withdrawn')),
    PRIMARY KEY (mailbox, work_id)
);
CREATE INDEX mail_terminal_order ON harness.mail_terminal (mailbox, position DESC);

CREATE TABLE harness.mail_event (
    mailbox bigint NOT NULL REFERENCES harness.mailbox(id),
    id bigint GENERATED ALWAYS AS IDENTITY,
    actor oid NOT NULL,
    actor_name text NOT NULL,
    command text NOT NULL CHECK (command IN ('work', 'cancel', 'withdraw', 'service', 'defer')),
    target_id numeric CHECK (target_id >= 0 AND target_id = trunc(target_id)),
    observation jsonb NOT NULL,
    CHECK ((command IN ('service', 'defer')) = (target_id IS NULL)),
    PRIMARY KEY (mailbox, id)
);

CREATE FUNCTION harness._mail_nat(p_value jsonb) RETURNS numeric
LANGUAGE plpgsql IMMUTABLE SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    n numeric;
BEGIN
    IF jsonb_typeof(p_value) IS DISTINCT FROM 'number' THEN
        RAISE EXCEPTION 'mailbox argument must be a nonnegative integer' USING ERRCODE = '22023';
    END IF;
    n := p_value::numeric;
    IF n < 0 OR n <> trunc(n) THEN
        RAISE EXCEPTION 'mailbox argument must be a nonnegative integer' USING ERRCODE = '22023';
    END IF;
    RETURN trunc(n);
END
$$;

CREATE FUNCTION harness._mail_store(p_mailbox bigint) RETURNS jsonb
LANGUAGE sql STABLE SET search_path = pg_catalog, harness, pg_temp AS $$
    SELECT jsonb_build_object('queue',
        (SELECT coalesce(jsonb_agg(jsonb_build_object('tag', q.kind, 'id', q.work_id)
                                  ORDER BY q.position), '[]')
         FROM harness.mail_queue AS q WHERE q.mailbox = m.id),
        'processed', t.processed, 'withdrawn', t.withdrawn)
    FROM harness.mailbox AS m
    CROSS JOIN LATERAL (
        SELECT coalesce(jsonb_agg(h.work_id ORDER BY h.position DESC)
                        FILTER (WHERE h.disposition = 'processed'), '[]') AS processed,
               coalesce(jsonb_agg(h.work_id ORDER BY h.position DESC)
                        FILTER (WHERE h.disposition = 'withdrawn'), '[]') AS withdrawn
        FROM harness.mail_terminal AS h WHERE h.mailbox = m.id
    ) AS t
    WHERE m.id = p_mailbox
$$;

-- Called only with the mailbox row locked. Pending and terminal work are disjoint.
CREATE FUNCTION harness._mail_withdraw(p_mailbox bigint, p_work_id numeric) RETURNS boolean
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
BEGIN
    WITH removed AS (
        DELETE FROM harness.mail_queue AS q
        WHERE q.mailbox = p_mailbox AND q.kind = 'work' AND q.work_id = p_work_id
        RETURNING q.work_id
    )
    INSERT INTO harness.mail_terminal (mailbox, work_id, disposition)
    SELECT p_mailbox, removed.work_id, 'withdrawn' FROM removed;
    RETURN FOUND;
END
$$;

CREATE FUNCTION harness.mail_open(p_request jsonb) RETURNS jsonb
LANGUAGE plpgsql SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    mailbox_id bigint;
    total bigint;
    reserved bigint;
BEGIN
    PERFORM harness._require('controller');
    total := harness._mail_nat(p_request->'capacity')::bigint;
    reserved := harness._mail_nat(p_request->'reserve')::bigint;
    IF reserved > total THEN
        RAISE EXCEPTION 'mailbox reserve exceeds capacity' USING ERRCODE = '22023';
    END IF;
    INSERT INTO harness.mailbox (capacity, reserve) VALUES (total, reserved)
    RETURNING id INTO mailbox_id;
    RETURN jsonb_build_object('mailbox', mailbox_id);
END
$$;

CREATE FUNCTION harness.mail(p_request jsonb) RETURNS jsonb
LANGUAGE plpgsql SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    mailbox_id bigint;
    command text;
    target_id numeric;
    box harness.mailbox%ROWTYPE;
    head harness.mail_queue%ROWTYPE;
    work_delta bigint := 0;
    cancel_delta bigint := 0;
    removed boolean;
    event jsonb;
    result jsonb;
    observation jsonb;
BEGIN
    PERFORM harness._require('controller');
    mailbox_id := harness._mail_nat(p_request->'mailbox')::bigint;
    command := p_request->>'command';
    IF command IN ('work', 'cancel', 'withdraw') THEN
        target_id := harness._mail_nat(p_request->'id');
    ELSIF command IN ('service', 'defer') THEN
        IF p_request ? 'id' THEN
            RAISE EXCEPTION 'mailbox % does not take an id', command USING ERRCODE = '22023';
        END IF;
    ELSE
        RAISE EXCEPTION 'unrecognized mailbox command' USING ERRCODE = '22023';
    END IF;

    -- Order all observed decisions against the same mailbox state, even when
    -- the queue is unchanged. Queue mutations also version this row.
    SELECT m.* INTO box FROM harness.mailbox AS m WHERE m.id = mailbox_id FOR NO KEY UPDATE;
    IF NOT FOUND THEN
        RAISE EXCEPTION 'unknown mailbox %', mailbox_id USING ERRCODE = '55000';
    END IF;

    IF command = 'defer' THEN
        event := jsonb_build_object('tag', 'defer');
        result := '"deferred"';
    ELSE
        CASE command
            WHEN 'work', 'cancel' THEN
                event := jsonb_build_object('tag', 'arrive', 'item',
                                            jsonb_build_object('tag', command, 'id', target_id));
                result := '"refused"';
                IF box.work_count + box.cancel_count < box.capacity AND (
                    (command = 'cancel' AND box.cancel_count < box.reserve) OR
                    (command = 'work' AND box.work_count < box.capacity - box.reserve
                     AND NOT EXISTS (SELECT 1 FROM harness.mail_queue AS q
                                     WHERE q.mailbox = mailbox_id AND q.kind = 'work' AND q.work_id = target_id)
                     AND NOT EXISTS (SELECT 1 FROM harness.mail_terminal AS t
                                     WHERE t.mailbox = mailbox_id AND t.work_id = target_id))
                ) THEN
                    INSERT INTO harness.mail_queue (mailbox, kind, work_id)
                    VALUES (mailbox_id, command, target_id);
                    IF command = 'work' THEN
                        work_delta := 1;
                    ELSE
                        cancel_delta := 1;
                    END IF;
                    result := '"accepted"';
                END IF;
            WHEN 'withdraw' THEN
                removed := harness._mail_withdraw(mailbox_id, target_id);
                IF removed THEN
                    work_delta := -1;
                END IF;
                observation := jsonb_build_object('tag', 'withdraw', 'result', removed);
            WHEN 'service' THEN
                event := jsonb_build_object('tag', 'service');
                SELECT q.* INTO head FROM harness.mail_queue AS q
                WHERE q.mailbox = mailbox_id ORDER BY q.position LIMIT 1;
                IF NOT FOUND THEN
                    result := '"empty"';
                ELSE
                    DELETE FROM harness.mail_queue AS q
                    WHERE q.mailbox = mailbox_id AND q.position = head.position;
                    IF head.kind = 'work' THEN
                        INSERT INTO harness.mail_terminal (mailbox, work_id, disposition)
                        VALUES (mailbox_id, head.work_id, 'processed');
                        work_delta := -1;
                        result := jsonb_build_object('tag', 'processed', 'id', head.work_id);
                    ELSE
                        cancel_delta := -1;
                        IF harness._mail_withdraw(mailbox_id, head.work_id) THEN
                            work_delta := -1;
                            result := jsonb_build_object('tag', 'withdrawn', 'id', head.work_id);
                        ELSE
                            result := jsonb_build_object('tag', 'tooLate', 'id', head.work_id);
                        END IF;
                    END IF;
                END IF;
        END CASE;

        IF work_delta <> 0 OR cancel_delta <> 0 THEN
            UPDATE harness.mailbox AS m
            SET work_count = m.work_count + work_delta, cancel_count = m.cancel_count + cancel_delta
            WHERE m.id = mailbox_id;
        END IF;
    END IF;

    IF observation IS NULL THEN
        observation := jsonb_build_object('tag', 'environment', 'event', event, 'result', result);
    END IF;
    INSERT INTO harness.mail_event (mailbox, actor, actor_name, command, target_id, observation)
    VALUES (mailbox_id, (SELECT oid FROM pg_roles WHERE rolname = session_user),
            session_user, command, target_id, observation);
    RETURN jsonb_build_object('observation', observation, 'store', harness._mail_store(mailbox_id));
END
$$;

CREATE FUNCTION harness.mail_view(p_request jsonb) RETURNS jsonb
LANGUAGE plpgsql STABLE SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    mailbox_id bigint;
    store jsonb;
BEGIN
    PERFORM harness._require('controller');
    mailbox_id := harness._mail_nat(p_request->'mailbox')::bigint;
    store := harness._mail_store(mailbox_id);
    IF store IS NULL THEN
        RAISE EXCEPTION 'unknown mailbox %', mailbox_id USING ERRCODE = '55000';
    END IF;
    RETURN store;
END
$$;
