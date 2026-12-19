"""Driver/cluster controls with no harness installed; never an integration pass."""
from shutil import copyfile

from fixture import Fixture, SqlError


def run(pg_config, keep=False):
    f = Fixture(pg_config, keep=keep, absent=True)
    try:
        f.start_database()
        # Positive test of PostgreSQL's staged extension_control_path search.
        installed = f.pg_path('--sharedir') / 'extension'
        for path in installed.glob('plpgsql*'):
            copyfile(path, f.control / path.name)
        f.sql('admin', 'DROP EXTENSION plpgsql; CREATE EXTENSION plpgsql')
        assert f.sql('admin', "SELECT installed_version FROM pg_available_extensions WHERE name='plpgsql'")[
            'rows'] == [['1.0']]
        f.sql('admin', 'CREATE ROLE work_a LOGIN; CREATE ROLE work_b LOGIN')
        f.sql('admin', 'CREATE TABLE probe (n integer PRIMARY KEY); GRANT SELECT, INSERT ON probe TO work_a, work_b')
        for role in ('work_a', 'work_b'):
            f.request('connect', session=role, role=role)
            assert f.sql(role, 'SELECT session_user')['rows'] == [[role]]
        assert len(set(f.pids.values())) == 3

        f.request('begin', session='work_a')
        f.sql('work_a', 'INSERT INTO probe VALUES (11)')
        assert f.request('status', session='work_a')['transaction'] == 'inTransaction'
        assert f.sql('work_a', 'TABLE probe')['rows'] == [['11']]
        assert f.sql('work_b', 'TABLE probe')['rows'] == []
        f.request('rollback', session='work_a')
        assert f.sql('work_b', 'TABLE probe')['rows'] == []
        assert f.request('status', session='work_a')['transaction'] == 'idle'

        f.request('queue', job='absent-call', session='work_a', method='claim', args={})
        assert f.sql('work_b', 'SELECT 1')['rows'] == [['1']]
        try:
            f.request('collect', job='absent-call')
        except SqlError as exc:
            assert exc.sqlstate == '3F000', str(exc)
        else:
            raise AssertionError('queued absent schema call passed')
        assert f.request('status', session='work_a')['transaction'] == 'idle'

        f.sql('work_b', 'INSERT INTO probe VALUES (12)')
        f.request('begin', session='work_a')
        f.sql('work_a', 'INSERT INTO probe VALUES (13)')
        original = f.pids['work_a']
        f.kill('work_a')
        assert f.pids['work_a'] != original and f.sql('work_a', 'TABLE probe')['rows'] == [['12']]
        f.request('begin', session='work_a')
        f.sql('work_a', 'INSERT INTO probe VALUES (14)')
        f.restart()
        assert f.sql('work_b', 'TABLE probe')['rows'] == [['12']]
        version, flush, sync = f.sql('admin', '''SELECT current_setting('server_version_num'),
                    current_setting('fsync'), current_setting('synchronous_commit')''')['rows'][0]
        assert version.startswith('19') and flush == sync == 'on'
        print(f'PASS driver fixture: PG {version}, staged PL/pgSQL, SQLSTATE, rollback, backend loss and immediate restart')
    finally:
        f.close()
