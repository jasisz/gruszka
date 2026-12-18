"""Exercise the shell gates without installing external corpora or a checker."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class GateTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = self.root = Path(tmp.name)
        scripts = root / "scripts"
        scripts.mkdir()
        for script in ("gates.sh", "gates_all.sh", "parity.sh", "run_tests.sh", "run_perf.sh"):
            shutil.copy(Path(__file__).with_name(script), scripts)

        def executable(name, code):
            p = root / name
            p.write_text("#!/bin/bash\n" + code + "\n")
            p.chmod(0o755)
            return str(p)

        arena = root / "arena"
        for name in ("arena/good/pass", "arena/bad/fail", "tests/adv/good_vector",
                     "tests/adv/bad_vector"):
            p = root / (name + ".ndjson")
            p.parent.mkdir(parents=True, exist_ok=True)
            p.touch()
        executable("tests/only.sh", "echo ONLYDONE bad=0")
        shutil.copy(Path(__file__).resolve().parents[1] / "tests/deep.sh", root / "tests")
        (scripts / "deep_vectors.py").write_text("""
from pathlib import Path
import sys
for kind in ("good", "bad"):
    (Path(sys.argv[1]) / f"case_{kind}.ndjson").write_bytes(b"fixture")
""")
        self.checker = executable("checker", """
case "$1" in
  */case_good.ndjson)
    if [ -n "$DECLINE_DEFAULT" ] && [ -z "$GRUSZKA_STACK_MB" ]; then
      echo 'declined: stack limit'; exit 2
    fi
    if [ "$GRUSZKA_STACK_MB" = 4 ]; then
      echo 'declined: stack limit'; exit "${SMALL_RC:-2}"
    fi
    echo "${DEEP_TEXT:-accepted}"; exit "${DEEP_RC:-0}" ;;
  */case_bad.ndjson) echo 'rejected: wrong type'; exit "${BAD_RC:-1}" ;;
  bad/*|*/bad_*) echo "${BAD_TEXT:-rejected: wrong type}"; exit "${BAD_RC:-1}" ;;
  */rejection.susz) echo 'rejected: wrong type'; exit 1 ;;
  */decline.susz) echo 'declined: unsupported'; exit 2 ;;
esac
echo accepted
case "$1" in
  good/*)
    if [ "$SK_ORDER" = file ]; then exit "${FILE_RC:-0}"; fi
    exit "${ARENA_RC:-0}" ;;
  */good_*) exit "${ADV_RC:-0}" ;;
  either/*) exit "${EITHER_RC:-0}" ;;
  *.susz)
    if [ "$SK_SESSION_DECLS" = 2 ]; then exit "${SESSION_RC:-0}"; fi
    exit "${CORPUS_RC:-0}" ;;
esac
""")
        self.oracle = root / "data/m4/pestka-verdicts.txt"
        self.oracle.parent.mkdir(parents=True)
        self.oracle.write_text("init accepted\n")
        (root / "sz").mkdir()
        (root / "sz/init.susz").write_bytes(b"fixture")
        self.env = dict(PATH=os.environ["PATH"], ARENA_TESTS=str(arena),
                        CAP=executable("cap", 'shift 2; exec "$@"'),
                        GRUSZKA_WORK=str(root), GATES_CORPORA="init")

    def check(self, ok, script="gates.sh", *args, **env):
        command = [self.root / "scripts" / script, self.checker, *args]
        result = subprocess.run(command, cwd=self.root, env={**self.env, **env},
                                capture_output=True, text=True, timeout=15)
        self.assertEqual(result.returncode, 0 if ok else 1, result.stdout + result.stderr)
        return result.stdout

    def test_valid_suite_and_explicit_corpus_skip(self):
        self.check(True)
        self.oracle.unlink()
        self.check(True, GATES_CORPORA="")

    def test_missing_or_empty_arena(self):
        self.check(False, ARENA_TESTS=str(self.root / "missing"))
        (self.root / "arena/bad/fail.ndjson").unlink()
        self.check(False)
        (self.root / "arena/good/pass.ndjson").unlink()
        self.check(False)

    def test_perf_verdicts_and_measurements(self):
        # Fake the cap and timer. No platform-specific counters are needed.
        cap = self.root / "test cap"
        cap.write_text("""#!/bin/bash
shift 2
[ "$2" = -o ] || exit 3
case "$4" in
  -l) rss=2097152; n=4 ;;
  -f) rss=2048; n=5 ;;
  *) exit 3 ;;
esac
if [ -z "$NO_TIME" ]; then
  printf '0.04 real\n%s maximum resident set size\n' "$rss" > "$3"
fi
shift "$n"
[ -f "$2" ] && [ "$3" = 4 ] || exit 3
exec "$@"
""")
        cap.chmod(0o755)
        self.checker = "./checker"
        arena = self.root / "perf suite"

        def check(ok, **env):
            return self.check(ok, "run_perf.sh", "4", CAP="./test cap", ARENA_TESTS=str(arena), **env)

        check(False)
        for group in ("good", "bad"):
            case = arena / group / "perf/with spaces.ndjson"
            case.parent.mkdir(parents=True)
            case.touch()
        for os_type in ("darwin", "linux-gnu"):
            out = check(True, OSTYPE=os_type)
            self.assertEqual(out.count("2MiB"), 2)
            self.assertEqual(out.count("0.04s"), 2)
        check(False, NO_TIME="1")
        check(False, BAD_RC="0", BAD_TEXT="accepted")
        self.assertIn("declined:", check(False, BAD_RC="2", BAD_TEXT="declined: unsupported"))
        check(False, BAD_RC="137")
        check(False, ARENA_RC="142")
        case.unlink()
        check(False)

    def test_missing_vectors_and_subset_runner(self):
        runner = self.root / "tests/only.sh"
        runner.rename(self.root / "only.sh")
        self.check(False)
        (self.root / "only.sh").rename(runner)
        for p in (self.root / "tests/adv").glob("*.ndjson"):
            p.unlink()
        self.check(False)

    def test_either_with_spaces_still_checks_exit_status(self):
        either = self.root / "arena/either"
        either.mkdir()
        (either / "case with spaces.ndjson").touch()
        self.check(True, "run_tests.sh")
        self.check(False, "run_tests.sh", EITHER_RC="137")

    def test_verdict_must_match_exit_status(self):
        for key in ("ARENA_RC", "ADV_RC", "CORPUS_RC"):
            with self.subTest(key=key):
                self.check(False, **{key: "1"})
        self.check(False, BAD_RC="137")
        self.check(False, ADV_RC="142")

    def test_oracle_must_supply_one_verdict_per_corpus(self):
        for text in ("", "other accepted\n", "init a\n", "init accepted\ninit accepted\n"):
            with self.subTest(text=text):
                self.oracle.write_text(text)
                self.check(False, "parity.sh", "init")
        self.oracle.unlink()
        self.check(False, "parity.sh", "init")

    def test_deep_verdict_must_match_exit_status(self):
        self.check(True, "../tests/deep.sh")
        for name, status in (("DEEP_RC", "137"), ("BAD_RC", "0"), ("SMALL_RC", "142")):
            with self.subTest(name=name):
                self.check(False, "../tests/deep.sh", **{name: status})
        self.check(False, "../tests/deep.sh", DEEP_RC="137", DEEP_TEXT="error:0:accepted")
        self.check(False, "../tests/deep.sh", DECLINE_DEFAULT="1")
        (self.root / "scripts/deep_vectors.py").write_text("")
        self.check(False, "../tests/deep.sh")

    def test_missing_corpus(self):
        self.check(False, GATES_CORPORA="init\nmissing")
        (self.root / "sz/init.susz").unlink()
        self.check(False, "parity.sh", "init")

    def test_expected_nonzero_verdicts(self):
        self.oracle.write_text("rejection rejected\ndecline declined\n")
        for name in ("rejection", "decline"):
            (self.root / f"sz/{name}.susz").write_bytes(b"fixture")
        self.check(True, GATES_CORPORA="rejection decline")

    def test_all_gates_propagate_file_order_and_session_failures(self):
        names = "init std con-leche reachability cedar etale".split()
        self.oracle.write_text("".join(f"{name} accepted\n" for name in names))
        for name in names:
            (self.root / f"sz/{name}.susz").write_bytes(b"fixture")
        self.check(True, "gates_all.sh")
        self.check(False, "gates_all.sh", FILE_RC="1")
        self.check(False, "gates_all.sh", SESSION_RC="1")


if __name__ == "__main__":
    unittest.main()
