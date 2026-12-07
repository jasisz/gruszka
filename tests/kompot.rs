// Kompot end to end on a small export: --brew, `susz::carry::carry`, then
// --drink with the sample's allow-lists derived from the Susz file
// (susz::allow::Allow, from the load's terms): none with --kompot-sample 0, every carried
// declaration trapped with a sample as large as the carried ones.

use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_gruszka");

fn tmp(name: &str) -> String {
    std::env::temp_dir()
        .join(format!("gruszka-kompot-{}-{name}", std::process::id()))
        .to_string_lossy()
        .into_owned()
}

/// Exit status, stdout and stderr; without the allow-list cross-check.
fn run(args: &[&str]) -> (i32, String, String) {
    run_check(args, false)
}

/// `run`, with `GRUSZKA_KOMPOT_ALLOW_CHECK` set when `check`.
fn run_check(args: &[&str], check: bool) -> (i32, String, String) {
    let mut c = Command::new(BIN);
    c.args(args).env_remove("GRUSZKA_KOMPOT_ALLOW_CHECK");
    if check {
        c.env("GRUSZKA_KOMPOT_ALLOW_CHECK", "1");
    }
    let o = c.output().unwrap();
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).into_owned(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
    )
}

#[test]
fn a_sample_of_zero_traps_nothing_and_a_full_one_traps_every_carried_declaration() {
    let src = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/adv/good_cases_direct_second_field.ndjson"
    );
    let (s, _) = susz::pack::pack_to_vec(
        src,
        &susz::pack::Options {
            index: true,
            threads: 1,
        },
    )
    .unwrap();
    let sp = tmp("x.susz");
    std::fs::write(&sp, &s).unwrap();
    let (k, k2) = (tmp("x.kompot"), tmp("x2.kompot"));
    let (rc, out, err) = run(&["--brew", &k, &sp, "1"]);
    assert_eq!(rc, 0, "{out}{err}");
    let kk = susz::kompot::Kompot::read(&std::fs::read(&k).unwrap()).unwrap();
    let (kc, sum) = susz::carry::carry(&s, &kk, &s, 1).unwrap();
    assert!(sum.carried > 0);
    std::fs::write(&k2, kc.to_bytes()).unwrap();
    // no sample: nothing trapped, no allow-list derived
    let (rc, out, err) = run(&["--drink", &k2, "--kompot-sample", "0", &sp, "1"]);
    assert_eq!(rc, 0, "{out}{err}");
    assert!(
        out.contains(&format!("{} carried from", sum.carried)),
        "{out}"
    );
    assert!(err.contains("a sample of 0"), "{err}");
    assert!(!err.contains("allow-lists"), "{err}");
    // every carried declaration in the sample, each trapped with its
    // derived allow-list, all accepted
    let (rc, out, err) = run(&[
        "--drink",
        &k2,
        "--kompot-sample",
        "1000000",
        "--kompot-seed",
        "1",
        &sp,
        "1",
    ]);
    assert_eq!(rc, 0, "{out}{err}");
    assert!(out.contains(" 0 carried from"), "{out}");
    assert!(
        err.contains(&format!("allow-lists of {} declarations", sum.carried)),
        "{err}"
    );
    // the cross-check is not a setting: K brewed without it is drunk with
    // it, and the load's allow-lists equal the file's (`allow-check`)
    #[cfg(feature = "allow-check")]
    {
        let (rc, out, err) = run_check(
            &[
                "--drink",
                &k2,
                "--kompot-sample",
                "1000000",
                "--kompot-seed",
                "1",
                &sp,
                "1",
            ],
            true,
        );
        assert_eq!(rc, 0, "{out}{err}");
        assert!(
            err.contains(&format!(
                "allow check: {} carried declarations",
                sum.carried
            )) && err.contains(" 0 mismatches"),
            "{err}"
        );
    }
    for f in [&sp, &k, &k2] {
        let _ = std::fs::remove_file(f);
    }
}
