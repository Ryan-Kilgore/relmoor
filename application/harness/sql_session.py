"""Interactive psql connection for observing disposable fixtures."""
import select
import subprocess

from runtime_cluster import require


class Session:
    def __init__(self, command):
        self.command = command

    def __enter__(self):
        self.process = subprocess.Popen(
            self.command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1,
        )
        return self

    def send(self, sql):
        self.process.stdin.write(sql + '\n')
        self.process.stdin.flush()

    def answer(self):
        require(select.select([self.process.stdout], [], [], 8)[0], 'session answer timed out')
        line = self.process.stdout.readline()
        require(bool(line), 'session exited before returning a result')
        return line.strip()

    def execute(self, sql):
        self.send(sql)
        return self.answer()

    def __exit__(self, *_):
        try:
            self.process.stdin.close()
            self.process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait(timeout=5)
        finally:
            self.process.stdout.close()
