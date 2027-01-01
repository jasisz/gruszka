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
        &susz::pack::Options { threads: 1 },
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

#[test]
fn changing_only_the_add_helper_invalidates_a_native_multiplication() {
    // The final theorem and Nat.mul and Nat.add themselves are identical.
    // The step of Nat.add._f loses its successor in the second file.
    let pack = |name| {
        susz::pack::pack_to_vec(
            &format!("tests/adv/{name}.ndjson"),
            &susz::pack::Options { threads: 1 },
        )
        .unwrap()
        .0
    };
    let good = pack("good_natop_real_mul");
    let changed = pack("bad_natop_real_mul_fake_helper");
    let sp = tmp("nat.susz");
    let k = tmp("nat.kompot");
    std::fs::write(&sp, &good).unwrap();
    let (rc, out, err) = run(&["--brew", &k, &sp, "1"]);
    assert_eq!(rc, 0, "{out}{err}");
    let brewed = susz::kompot::Kompot::read(&std::fs::read(&k).unwrap()).unwrap();
    for (bytes, same) in [(&good, true), (&changed, false)] {
        let (carried, _) = susz::carry::carry(&good, &brewed, bytes, 1).unwrap();
        assert_eq!(
            *carried.outcomes.last().unwrap() == susz::kompot::Outcome::Carried,
            same,
            "native consumer, same file = {same}"
        );
        std::fs::write(&sp, bytes).unwrap();
        std::fs::write(&k, carried.to_bytes()).unwrap();
        // Audit the entire unchanged trace and exercise the unsampled
        // cache on the changed file.
        let sample = if same { "10000" } else { "0" };
        let (rc, out, err) = run(&["--drink", &k, "--kompot-sample", sample, &sp, "1"]);
        assert_eq!(rc, i32::from(!same), "{out}{err}");
        if !same {
            assert!(out.contains("rejected: natopProbe:"), "{out}{err}");
        }
    }
    for f in [sp, k] {
        std::fs::remove_file(f).unwrap();
    }
}

#[test]
fn byte_reads_follow_the_conversion_and_helper_even_when_declared_later() {
    use susz::kompot::{self, Kompot, Outcome, Part, Trace};
    let pack = |case| {
        susz::pack::pack_to_vec(&format!("tests/adv/{case}.ndjson"), &susz::pack::Options { threads: 1 })
            .unwrap()
            .0
    };
    let good = pack("good_bytes_native");
    let sp = tmp("bytes.susz");
    let k = tmp("bytes.kompot");
    std::fs::write(&sp, &good).unwrap();
    let (rc, out, err) = run(&["--brew", &k, &sp, "1"]);
    assert_eq!(rc, 0, "{out}{err}");
    let brewed = Kompot::read(&std::fs::read(&k).unwrap()).unwrap();
    let parts = susz::parts::parts(&good, 1).unwrap();
    let trace = brewed.traces.last().unwrap();
    for path in [&["ByteArray", "getAsNat!"][..], &["readByte"], &["UInt8", "ofNat"]] {
        let row = parts.lookup(&susz::parts::name_hash(&kompot::name(path))).unwrap();
        assert!(
            trace.reads.contains(&Trace::read(row, Part::Value)),
            "{path:?} {trace:?}"
        );
    }
    for (bytes, same) in [
        (good.clone(), true),
        (pack("bad_bytes_one"), false),
        (pack("bad_bytes_of_nat"), false),
    ] {
        for traces in [true, false] {
            let options = susz::carry::Options {
                traces,
                ..Default::default()
            };
            let (carried, summary) = susz::carry::carry_opts(&good, &brewed, &bytes, &options).unwrap();
            assert_eq!(summary.static_refused, None);
            assert_eq!(*carried.outcomes.last().unwrap() == Outcome::Carried, same, "{trace:?}");
            std::fs::write(&sp, &bytes).unwrap();
            std::fs::write(&k, carried.to_bytes()).unwrap();
            let sample = if same { "10000" } else { "0" };
            let (rc, out, err) = run_check(
                &["--drink", &k, "--kompot-sample", sample, &sp, "1"],
                cfg!(feature = "allow-check"),
            );
            assert_eq!(rc, i32::from(!same), "{out}{err}");
            if !same {
                assert!(out.contains("rejected: byteProbe:"), "{out}{err}");
            }
        }
    }
    for f in [sp, k] {
        std::fs::remove_file(f).unwrap();
    }
}

#[test]
fn changing_only_the_annotation_body_invalidates_the_recursor() {
    use susz::kompot::{Kompot, Outcome};
    let src = tmp("annotation.ndjson");
    let sp = tmp("annotation.susz");
    let k = tmp("annotation.kompot");
    for (case, original, other) in [("unary", "outParam", "semiOutParam"), ("binary", "optParam", "autoParam")] {
        for name in [original, other] {
            let pack = |label| {
                let path = format!("tests/adv/{label}_annotation_{case}.ndjson");
                let text = std::fs::read_to_string(path).unwrap().replace(original, name);
                std::fs::write(&src, text).unwrap();
                susz::pack::pack_to_vec(&src, &susz::pack::Options { threads: 1 }).unwrap().0
            };
            let good = pack("good");
            let bad = pack("bad");
            std::fs::write(&sp, &good).unwrap();
            let (rc, out, err) = run(&["--brew", &k, &sp, "1"]);
            assert_eq!(rc, 0, "{name} {out}{err}");
            let brewed = Kompot::read(&std::fs::read(&k).unwrap()).unwrap();
            for (bytes, same) in [(&good, true), (&bad, false)] {
                let (carried, _) = susz::carry::carry(&good, &brewed, bytes, 1).unwrap();
                assert_eq!(*carried.outcomes.last().unwrap() == Outcome::Carried, same, "{name}");
                std::fs::write(&sp, bytes).unwrap();
                std::fs::write(&k, carried.to_bytes()).unwrap();
                let sample = if same { "10000" } else { "0" };
                let (rc, out, err) = run(&["--drink", &k, "--kompot-sample", sample, &sp, "1"]);
                assert_eq!(rc, i32::from(!same), "{name} {out}{err}");
                if !same {
                    assert!(out.contains("rejected: D:"), "{name} {out}{err}");
                }
            }
        }
    }
    for path in [src, sp, k] {
        std::fs::remove_file(path).unwrap();
    }
}
