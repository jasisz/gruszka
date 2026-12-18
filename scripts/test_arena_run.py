"""Exercise the Arena wrapper without a compiler or external benchmarks."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class ArenaRunTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="arena test ")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.runner = self.root / "scripts/arena-run"
        self.runner.parent.mkdir()
        shutil.copy(Path(__file__).with_name("arena-run"), self.runner)
        self.input = self.root / "small input.ndjson"
        self.input.write_bytes(b"input")
        self.tmp = self.root / "temporary files"
        self.tmp.mkdir()
        self.packer = self.root / ".susz/bin/susz"
        self.packer.parent.mkdir(parents=True)
        self.packer.write_text("""#!/bin/sh
[ "$1" = pack ] && [ -r "$2" ] || exit 42
echo packed > "$3"
exit "${PACK_RC:-0}"
""")
        self.packer.chmod(0o755)
        checker = self.root / "test checker"
        checker.write_text("""#!/bin/sh
[ "$#" = 2 ] && [ -r "$1" ] || exit 42
case "$1" in -*) exit 42 ;; esac
[ "$2" = "${WORKERS:-4}" ] || exit 42
case "$1" in
  *.ndjson) [ -z "$EXTERNAL" ] || exit 42 ;;
  *) [ -n "$EXTERNAL" ] && [ "$(cat "$1")" = packed ] || exit 42 ;;
esac
case "$CHECK_RC" in
  1) echo 'rejected: proof'; exit 1 ;;
  2) echo 'declined: limit'; exit 2 ;;
esac
echo accepted
""")
        checker.chmod(0o755)
        self.env = dict(PATH=os.environ["PATH"], TMPDIR=str(self.tmp), GRUSZKA=str(checker))

    def check(self, code, *args, **env):
        p = subprocess.run([self.runner, self.input.name, *args], cwd=self.root,
                           capture_output=True, text=True, timeout=10, env={**self.env, **env})
        self.assertEqual(p.returncode, code, (p.stdout, p.stderr))
        self.assertTrue(p.stdout.startswith(("accepted", "rejected:", "declined:")[code]), p.stdout)
        self.assertEqual(list(self.tmp.iterdir()), [])

    def test_small_file_is_checked_directly(self):
        self.packer.unlink()
        self.check(0)
        self.check(1, "3", WORKERS="3", CHECK_RC="1")
        self.check(2, CHECK_RC="2")
        self.input = self.input.rename(self.root / "--progress=1.ndjson")
        self.check(0)

    def test_worker_count_cannot_select_help(self):
        self.check(2, "--help")
        self.check(2, "-h", SUSZ=str(self.packer))

    def test_explicit_packer_and_other_suffix(self):
        self.check(0, SUSZ=str(self.packer), EXTERNAL="1")
        self.input = self.input.rename(self.root / "other name")
        self.check(0, EXTERNAL="1")
        for status, code in [(1, 1), (2, 2), (137, 2)]:
            self.check(code, EXTERNAL="1", PACK_RC=str(status))

    def test_read_buffer_boundary(self):
        self.input.write_bytes(bytes(512 * 1024))
        self.check(0)
        with self.input.open("ab") as f:
            f.write(b"!")
        self.check(0, EXTERNAL="1")
        self.check(1, EXTERNAL="1", CHECK_RC="1")


if __name__ == "__main__":
    unittest.main()
