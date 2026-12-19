CREATE TRIGGER app_primitive_guard BEFORE INSERT OR UPDATE OR DELETE ON harness.app_primitive
FOR EACH ROW EXECUTE FUNCTION harness._app_guard_primitive();
CREATE TRIGGER app_primitive_param_guard BEFORE INSERT OR UPDATE OR DELETE ON harness.app_primitive_param
FOR EACH ROW EXECUTE FUNCTION harness._app_guard_primitive();
CREATE TRIGGER app_definition_tool_pin_guard BEFORE INSERT OR UPDATE OR DELETE ON harness.app_definition_tool
FOR EACH ROW EXECUTE FUNCTION harness._app_guard_pin();
CREATE TRIGGER app_tool_pin_guard BEFORE UPDATE OF action, primitive_id ON harness.app_tool
FOR EACH ROW EXECUTE FUNCTION harness._app_guard_pin();
CREATE TRIGGER app_definition_tool_freeze BEFORE INSERT ON harness.app_definition_tool
FOR EACH ROW EXECUTE FUNCTION harness._app_freeze_primitive();
CREATE TRIGGER app_tool_freeze BEFORE INSERT OR UPDATE OF primitive_id ON harness.app_tool
FOR EACH ROW EXECUTE FUNCTION harness._app_freeze_primitive();
CREATE TRIGGER app_project_node AFTER UPDATE OF node ON harness.run
FOR EACH ROW WHEN (OLD.node IS DISTINCT FROM NEW.node) EXECUTE FUNCTION harness._app_project_node();

CREATE OR REPLACE TRIGGER app_definition_seal_guard BEFORE UPDATE OR DELETE ON harness.app_definition
FOR EACH ROW WHEN (OLD.tools_sealed) EXECUTE FUNCTION harness._app_guard_pin();

-- Claim-address changes revoke a published or merely armed delivery permit.
-- All addressed open operations participate, independent of recipient naming.
CREATE TRIGGER app_fence_dispatch
BEFORE UPDATE OF generation, recipient, worker, obligation ON harness.operation
FOR EACH ROW WHEN (
    OLD.worker IS NOT NULL AND OLD.generation > 0 AND OLD.obligation = 'open'
    AND (OLD.generation IS DISTINCT FROM NEW.generation
        OR OLD.recipient IS DISTINCT FROM NEW.recipient
        OR OLD.worker IS DISTINCT FROM NEW.worker
        OR OLD.obligation IS DISTINCT FROM NEW.obligation)
) EXECUTE FUNCTION harness._app_fence_dispatch();

-- A column-list trigger also rejects UPDATE OF an immutable column writing the
-- same value. The normal one-time link leaves the original TOAST value alone.
CREATE TRIGGER app_v2_tool_input_frozen BEFORE UPDATE OF execution, epoch, ordinal, arguments,
    arguments_json, arguments_sha256, snapshot_sha256, resource_path OR DELETE ON harness.app_tool
    FOR EACH ROW EXECUTE FUNCTION harness._app_v2_tool_immutable();
CREATE TRIGGER app_v2_tool_grant_frozen BEFORE UPDATE OR DELETE ON harness.app_v2_tool_grant
    FOR EACH ROW EXECUTE FUNCTION harness._app_v2_tool_immutable();

CREATE TRIGGER app_execution_v2_tool_insert AFTER INSERT ON harness.app_execution
FOR EACH ROW WHEN (NEW.v2 AND NEW.state IN ('waiting', 'doing', 'canceling'))
EXECUTE FUNCTION harness._app_v2_wake_tool_scheduler();

CREATE TRIGGER app_execution_v2_tool_transition AFTER UPDATE OF state, epoch ON harness.app_execution
FOR EACH ROW WHEN (NEW.v2 AND NEW.state IN ('waiting', 'doing', 'canceling')
    AND (OLD.state, OLD.epoch) IS DISTINCT FROM (NEW.state, NEW.epoch))
EXECUTE FUNCTION harness._app_v2_wake_tool_scheduler();

-- A residual can block a different execution (including across v1/v2).
CREATE TRIGGER app_residual_v2_tool_unblocked AFTER DELETE ON harness.app_residual
FOR EACH ROW EXECUTE FUNCTION harness._app_v2_wake_tool_scheduler();

CREATE TRIGGER app_execution_v2_ready_insert AFTER INSERT ON harness.app_execution
FOR EACH ROW WHEN (NEW.v2 AND NEW.state = 'ready')
EXECUTE FUNCTION harness._app_v2_wake_ready_scheduler();

CREATE TRIGGER app_execution_v2_ready_transition AFTER UPDATE OF state ON harness.app_execution
FOR EACH ROW WHEN (NEW.v2 AND NEW.state = 'ready' AND OLD.state IS DISTINCT FROM NEW.state)
EXECUTE FUNCTION harness._app_v2_wake_ready_scheduler();

CREATE TRIGGER app_v2_session_validate_labels BEFORE INSERT OR UPDATE OF labels ON harness.app_v2_session
FOR EACH ROW EXECUTE FUNCTION harness._app_v2_check_session_labels();

CREATE TRIGGER app_event_v2_summary AFTER INSERT ON harness.app_event
    REFERENCING NEW TABLE AS new_rows FOR EACH STATEMENT
    EXECUTE FUNCTION harness._app_v2_summary_event();
