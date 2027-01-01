//! A rowless group cannot borrow the first row of the next declaration.
//! A partial check still reads only through the last requested declaration.
use std::process::Command;

#[test]
fn empty_inductive_in_the_loaded_prefix() {
    let src = "tests/adv/bad_empty_inductive_between.ndjson";
    let (bytes, _) = susz::pack::pack_to_vec(src, &susz::pack::Options { threads: 1 }).ok().unwrap();
    let dir = std::env::temp_dir().join(format!("gruszka-empty-inductive-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let file = dir.join("between.susz");
    std::fs::write(&file, bytes).unwrap();
    for workers in ["1", "4"] {
        for (name, status, prefix) in [
            ("Before", 0, "checked: Before"),
            ("After", 1, "rejected: inductive declaration without types"),
        ] {
            let run = Command::new(env!("CARGO_BIN_EXE_gruszka"))
                .arg(&file).args([workers, "--only", name]).output().unwrap();
            let out = String::from_utf8_lossy(&run.stdout);
            assert_eq!(run.status.code(), Some(status), "{name} {out}");
            assert!(out.lines().last().is_some_and(|s| s.starts_with(prefix)), "{name} {out}");
        }
    }
    std::fs::remove_file(file).unwrap();
    std::fs::remove_dir(dir).unwrap();
}
