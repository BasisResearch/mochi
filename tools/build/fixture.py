"""Sandbox scheduler fixture. No production registration."""
import subprocess


class Worker:
    def build(self, root, targets, options):
        subprocess.run(['lake', '--rehash', *options, 'build', *targets], cwd=root, check=True)


def run(actions, execute):
    for action in actions:
        execute(action, Worker())
