//! A small export can have fewer jobs than the requested worker count.
//! Kompot binds the configured count, even when the scheduler needs fewer.
use std::io::Write;
use std::process::Command;

#[test]
fn tiny_exports_start_only_workers_with_work() {
    let dir = std::env::temp_dir().join(format!("gruszka-workers-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let input = dir.join("input.ndjson");
    let trace = dir.join("proof.kompot");
    for n in [0, 1, 3, 4, 5] {
        let mut f = std::fs::File::create(&input).unwrap();
        writeln!(f, "{}", r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"}}}"#).unwrap();
        writeln!(f, "{}", r#"{"ie":0,"sort":0}"#).unwrap();
        for i in 1..=n {
            writeln!(f, r#"{{"in":{i},"str":{{"pre":0,"str":"a{i}"}}}}"#).unwrap();
            writeln!(f, r#"{{"axiom":{{"levelParams":[],"name":{i},"type":0,"isUnsafe":false}}}}"#).unwrap();
        }
        drop(f);
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_gruszka"));
        if n == 1 {
            cmd.arg("--brew").arg(&trace);
        }
        let run = cmd
            .arg(&input)
            .arg("4")
            .env("SK_MEM_REPORT", "1")
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&run.stderr);
        assert!(run.status.success(), "{n}: {:?} {err}", run.stdout);
        assert_eq!(run.stdout, b"accepted\n");
        assert_eq!(
            err.lines().filter(|s| s.starts_with("MEM worker ")).count(),
            n.clamp(1, 4)
        );
        if n == 1 {
            let k = susz::kompot::Kompot::read(&std::fs::read(&trace).unwrap()).unwrap();
            assert_eq!(k.producer.workers, 4);
            std::fs::remove_file(&trace).unwrap();
        }
    }
    std::fs::remove_file(input).unwrap();
    std::fs::remove_dir(dir).unwrap();
}
