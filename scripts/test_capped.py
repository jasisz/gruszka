"""Check the exit statuses used by Gruszka's gates and the process-group caps."""

from pathlib import Path
import signal
import subprocess
import unittest

CAPPED = Path(__file__).resolve().with_name("capped")


class CapTests(unittest.TestCase):
    def run_command(self, command, mb=512, seconds=5):
        return subprocess.run([CAPPED, str(mb), str(seconds), "perl", "-e", command],
                              capture_output=True, text=True, timeout=10)

    def test_exit_status(self):
        # Exercise exits during the first sample and during the wait.
        for delay, status in [(0, 0), (0, 1), (0.1, 2), (0.35, 77)]:
            with self.subTest(delay=delay, status=status):
                p = self.run_command(f'select undef, undef, undef, {delay}; print "done"; exit {status}')
                self.assertEqual(p.returncode, status, p.stderr)
                self.assertEqual(p.stdout, "done")

    def test_signal(self):
        p = self.run_command('select undef, undef, undef, 0.1; kill "TERM", $$')
        self.assertEqual(p.returncode, 128 + signal.SIGTERM, p.stderr)

    def test_timeout(self):
        # A surviving grandchild would hold the captured pipes open.
        p = self.run_command('fork; sleep 20', seconds=0.3)
        self.assertEqual(p.returncode, 142, p.stderr)
        self.assertIn("killed after", p.stderr)

    def test_group_memory(self):
        # Only the grandchild exceeds the limit.
        p = self.run_command('if (!fork) { $buffer = "x" x (64 << 20); sleep 20 } wait', mb=32)
        self.assertEqual(p.returncode, 137, p.stderr)
        self.assertIn("killed at", p.stderr)


if __name__ == "__main__":
    unittest.main()
