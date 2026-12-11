<p align="center">
  <img src="logo.svg" alt="" width="96">
</p>

<h1 align="center">Gruszka</h1>

<p align="center">
  A Lean 4 kernel in Rust: normalization by evaluation, fed on Susz.
</p>

<p align="center">
  <a href="#try-it">Try it</a> ·
  <a href="#checking-part-of-a-file">Part of a file</a> ·
  <a href="#checking-again-with-kompot">Kompot</a> ·
  <a href="#what-it-checks">What it checks</a> ·
  <a href="#a-few-things-inside">A few things inside</a> ·
  <a href="#how-fast">How fast</a> ·
  <a href="#large-developments">Large developments</a> ·
  <a href="docs/architecture.md">Inside the kernel</a>
</p>

---

Gruszka checks Lean proofs with its own implementation of Lean's type
theory. Given an export of a Lean environment, it checks every declaration,
including universe levels, reduction and recursors, without involving Lean
itself in the check.

Its only input format is [Susz](https://github.com/jasisz/susz), a binary
form of [lean4export](https://github.com/leanprover/lean4export) files. The
`susz` tool converts an export in a couple of seconds, so the kernel never
needs to parse text.

Like the fastest kernels, Gruszka decides definitional equality by
**normalization by evaluation (NbE)**. Its knowledge of which work to skip
comes from [Pestka](https://github.com/jasisz/pestka), a substitution-based
kernel that paid for that knowledge first: Pestka's knowledge, NbE's speed,
and Susz for food.

It checks **all of mathlib** (702,040 declarations) in under nine seconds on
eight cores, in under 3 GB. [How fast →](#how-fast)
It has also checked whole exports of CFSG (39.7 million declarations, in
1 h 14 min on 64 workers), the Riemann hypothesis claim and FLT.
[Large developments →](#large-developments)

*Gruszka* is Polish for a pear. Dried pears are a classic *susz*, a pear has
*pestki* (pips) inside, and pear trees get rust. The Polish phrase *gruszki
na wierzbie*, pears on a willow, means a promise of the impossible, which is
what checking all of mathlib in ten seconds once sounded like.

## Try it

You need a Rust toolchain. From a checkout of this repository:

```sh
cargo build --release
cargo install susz
susz pack MyModule.ndjson MyModule.susz
target/release/gruszka MyModule.susz
```

`cargo install gruszka` installs the same binary from crates.io (both
checkers, Kompot included, from 0.3.3).

The last line contains the verdict, for example:

```text
accepted
```

Gruszka uses all cores by default, but you can pass a worker count as the
second argument, for example `MyModule.susz 1`. The verdict is the same for
any number of workers: each declaration sees only the environment before it
in the file, and Gruszka reports the first failure in file order.

If you need an export first, Lean and `lean4export` produce the file;
neither is needed when checking it.

`--progress` (or `--progress=SECS`) prints a line on stderr every 10 (or
SECS) seconds: declarations checked out of those to check, the process's
memory, and the three longest-running declarations in flight with their
elapsed time. It is off by default.

```text
progress: 30 s, 605928/1710994 declarations (35.4%), 4 workers busy, 8.93 GB; longest: WeierstrassCurve.ellipticNet_four (3.7 s), ...
```

## Checking part of a file

`--only` checks named declarations in a Susz file rather than the whole
file, exactly as Pestka's `--only` does. It requires the INDEX section,
which `susz pack` always writes (susz 0.7 or later); Gruszka declines a
file without it, or an ndjson file, with a message explaining why.

```sh
gruszka --only Nat.add_comm mathlib.susz                # one declaration
gruszka --only Nat.add_comm,List.map_id mathlib.susz    # several
gruszka --only 'Finset.*' mathlib.susz                  # every name under Finset
```

Names use dots, as Lean prints them, and a component that contains only
digits is numeric. `Foo.*` asks for every name under `Foo`, but not `Foo`
itself, while a constructor or recursor name asks for its inductive block.

After finding each name in INDEX, Gruszka reads MAIN from the beginning
through the record of the last requested declaration, then stops. It
decodes proof blocks only for the targets and for theorems unfolded by a
target.

A subset check has a narrower trust boundary. As in a full check, each
target is checked against the environment of everything before it in the
file, but the earlier declarations are handled differently:

- Inductive blocks and the quotient package before the last target are
  derived and compared with the file, as in a full check, because reduction
  relies on the recursor and quotient rules they add.
- Names must be new and universe parameters distinct, as always.
- Every other declaration before the last target, an axiom, definition,
  theorem or opaque constant that was not requested, is admitted as the file
  states it: its type and value are not checked, and a theorem's proof is
  not examined.
- Unsafe and partial declarations are skipped (a full check type-checks
  them, see [What it checks](#what-it-checks)). A target that is unsafe or
  partial is declined.

So a subset verdict holds only if the declarations admitted
unchecked are well typed. An ill-typed definition unfolded by a target
could make it pass or make a reduction run forever; only a full check can
vouch for the whole file.

| Last line | Exit code | Meaning |
| :--- | :---: | :--- |
| `checked: NAME (subset; N earlier declarations admitted unchecked)` | `0` | The targets check, given the declarations before them as stated. |
| `rejected: <declaration>: <why>` | `1` | A target fails, an inductive block or quotient before the last target fails, or the part read is malformed. |
| `declined: <why>` | `2` | A name is not found, the file has no INDEX, or Gruszka cannot judge. |
| `index invalid: <why>` | `2` | INDEX disagrees with the records; this says nothing about the file. |

With several targets, the output reads `checked: a,b (2 declarations;
subset; ...)`. A subset check never prints `accepted`.

Nothing in INDEX is trusted. Gruszka decodes the whole section with the
`susz` crate's checked reader, which checks sizes, front coding, strictly
increasing keys and that every declaration index is in range. As it reads
MAIN, Gruszka verifies for each target that the record is at the offset
given by INDEX, has the stated kind and proof block, and declares the name
that led to it. Any disagreement is `index invalid`. A name absent from
INDEX is `not found`: without reading all of MAIN, an INDEX that omits a
name is indistinguishable from a file that does not contain it.

All of mathlib, four workers, Gruszka and Pestka on the same file:

| Target | Gruszka | Pestka |
| :--- | ---: | ---: |
| `Int.neg_ediv` (early) | 0.09 s, 0.2 GB, 1.0 G | 0.27 s, 0.1 GB, 3.3 G |
| `CategoryTheory.FintypeCat.Action.isConnected_of_transitive` (middle) | 1.5 s, 1.2 GB, 16 G | 6.1 s, 2.0 GB, 51 G |
| `HenselianLocalRing.TFAE` (late) | 2.6 s, 1.8 GB, 24 G | 10.3 s, 3.3 GB, 76 G |

The figures show time, peak memory and instructions. Reading MAIN record by
record costs about twice as much per record as loading it for a full check:
for the late target, this accounts for 2.3 s of the 2.6, compared with
1.24 s to load all of MAIN in a full check.

<!-- milestone 26, data/m26 -->

## Checking again with Kompot

After a small change to a project, most declarations of the new export are
the same as before. Kompot lets Gruszka skip those: a first check writes
what each declaration read, `susz kompot carry` (susz 0.6 or later) works
out which declarations of the new export are unchanged, and the next check
checks only the rest and a random sample of what carried.

```sh
gruszka --brew old.kompot old.susz                         # full check; also writes old.kompot
susz kompot carry old.susz old.kompot new.susz new.kompot  # what carries to new.susz
gruszka --drink new.kompot new.susz                        # checks what did not carry, and a sample
```

- `--brew K` checks the whole file and writes the Kompot file K: each
  declaration's outcome and which parts of other constants its check read.
  Each declaration is checked on its own, without work shared with others,
  so it costs more than a plain run (about 5 % more instructions on CFSG's
  j3syl slice). The file is written after the check, rejections
  included, but not when a pinned file changed during the run or a
  declaration used work of another (then the run declines); a failed
  write is reported on stderr and leaves the verdict as it is.
- `--drink K` takes a file `susz kompot carry` wrote for this Susz file,
  from a file this same build brewed with the same settings; anything else
  is declined. Declarations that carried are not checked again, except a
  random sample checked with a trap: a read outside what the declaration
  read before ends the run, which then tells you to run a full check. The
  last line says how much was skipped: `accepted (N checked, M carried
  from <hash>)`. `--drink K' --brew K2` also writes a Kompot file for the
  next round, but only when every declaration it checked was accepted.
- `--kompot-sample N` sets the sample's size (default 1 % of the carried
  declarations, at least 20; `0` checks none), `--kompot-seed S` its seed
  (the seed used is printed). The sample is an audit, not a guarantee.

Use Kompot with Susz files: `susz kompot carry` reads Susz files, and an
ndjson input is only packed in memory (the bytes `susz pack` writes), with
K bound to those bytes. The Susz file and the
gruszka executable are pinned when the run starts
(identity, times, SHA-256) and checked again at the end; if either changed,
nothing is written and the run declines. `--brew` and `--drink` take a full
check, not `--only`. A plain run, without these options, records nothing
and costs nothing extra: the checker is built twice, with and without the
tracer, and a plain run uses the one without.

On slices of CFSG checked again after ten days of upstream changes, 88 to
100 % of declarations carried, and a check of the j3syl slice went from
51.7 s to 1.7 s. When the one heavy declaration of a slice changes, a check
with Kompot costs as much as a full one. Details, rules and measurements:
[docs/kompot.md](https://github.com/jasisz/susz/blob/main/docs/kompot.md)
in susz. Comparisons with other kernels (Arena, the tables below) are always
without Kompot.

## What it checks

Gruszka implements Lean's type theory, including:

- Universe polymorphism and definitional equality.
- Mutual and nested inductive types, with recursors built by Gruszka and
  compared with the export.
- Quotients, proof irrelevance, and the Nat and String literal extensions.
- The inductive flags of lean4export 3.2 (lean4#16595: impredicative, K,
  projections, eta, large elimination), checked by Lean's new rules and
  then used. An export without them is checked by the old rules; a file
  mixing the two is rejected.

The last output line and the exit code give the result:

| Output | Exit code | Meaning |
| :--- | :---: | :--- |
| `accepted` | `0` | The check passed. |
| `rejected: <declaration>: <why>` | `1` | The input failed a check. |
| `declined: <why>` | `2` | The input needs something Gruszka does not support. |

Axioms remain assumptions: Gruszka checks their types, but not proofs of
them. Unsafe and partial declarations stay outside the logical environment:
no safe declaration may use them. A full check still type-checks them, as
Lean's kernel does when they are added (unsafe ones may use unsafe
constants, and an unsafe definition itself), so an ill-typed unsafe or
partial declaration rejects the file even when nothing uses it. The
official replay (`leanchecker`) and Pestka skip such declarations instead
and accept that file.

**The whole file is untrusted, including the prelude.** A file can define
its own `Quot`, `Nat` or `Eq`, or state its own recursor rules. Gruszka
builds the quotient package and every recursor itself and compares
them with the file, checks the shape of the declarations used by the
built-in rules, and bounds-checks every reference it reads. Every kernel
change passes a gate of adversarial files, and Gruszka is run through a
differential fuzzer against the reference kernel: it accepts nothing the
reference kernel rejects.

## A few things inside

**Terms are never built.** Every expression is a Susz id. Environment terms
remain in columns throughout the run, while proof terms are decoded from
the file when their theorem is checked. Everything the checker creates is a
*value*: a weak-head form with closures over environments of values. There
is no term substitution, no universe instantiation into terms and no
reference counting.

**The same computation is one value.** Values, environments and spines are
hash-consed, so reaching the same computation twice yields the same id.
Equality is then often identity, and every route to a value shares its
attached caches, including its weak-head form and type.

**Values live for a session.** Until its arena fills, a worker keeps values
across many declarations so that later declarations can reuse earlier work.
It keeps only facts that hold in any later environment, stamping each one
with the declaration that produced it so that nothing travels backward in
file order. Inside one heavy declaration, a `whnf` call whose result
reaches few of the values it made gives the rest back (a *region*), so a
long kernel computation runs in bounded memory.

**What not to compute comes from Pestka.** A call walks through its
function's lambdas without creating values for them, while a `casesOn`
reduces only its major premise. Arguments in proof positions are not
compared once the preceding arguments agree, and an argument is never
evaluated if its binder body does not read it.

**Ways of comparing race.** When two values may be equal, there is no
order of unfolding that is right everywhere. Gruszka runs the reference
order first and lets other strategies take turns under doubling budgets,
taking the first conclusive answer, and inside the reference order it races
comparing a common head's arguments against unfolding it. Only answers the
reference would give count, so the race changes the time taken, never the
verdict. Courant and Leroy's concurrent convertibility checker (POPL 2026)
races at every node; Gruszka races whole strategies.

**Workers keep related declarations together.** Declarations are grouped by
namespace, and each worker takes a contiguous part of that order so that
related proofs meet the same session. A worker that runs out takes half of
the largest remaining part.

[Inside the kernel](docs/architecture.md) describes the data, values,
checking process and every soundness measure.

## How fast

To nie są gruszki na wierzbie.

These measurements check complete Susz exports with Gruszka 0.2.7 on an
Apple M2 Pro:

| Development | Declarations | Workers | Wall | Peak memory | Instructions |
| :--- | ---: | ---: | ---: | ---: | ---: |
| mathlib | 702,040 | 1 | 45 s | 1.4 GB | 380 G |
| mathlib | 702,040 | 4 | 14 s | 1.6 GB | 386 G |
| mathlib | 702,040 | 8 | 8.2 s | 1.9 GB | 392 G |
| FLT | 1.71 M | 4 | 3 min 41 s | 9.1 GB | 7000 G |
| FLT | 1.71 M | 8 | 2 min 7 s | 9.2 GB | 7150 G |

The FLT export contains the whole project and all its dependencies, not
only the cone of the two final theorems. Gruszka 0.2.8 is within 0.1% of
0.2.7 in instructions on both mathlib and FLT; the table does not report
0.2.8 time or memory measurements.

Setup: 2026-11-30, PGO build from `scripts/build-pgo.sh`, trained on Init at
1 worker. Peak memory is the macOS peak footprint, which counts compressed
pages and is not directly comparable with Linux maximum resident set size.

<!-- Mathlib used two runs per row: w1 45.2-47.1 s, w4 14.1-14.3 s,
     w8 8.2-9.0 s; load average 3-6. -->

- Packing mathlib from ndjson with `susz pack` on all twelve cores adds
  1.9 s and 35 G instructions. Packing the FLT export adds 37 s.
- On the [Lean Kernel Arena](https://arena.lean-lang.org) x86 runner,
  mathlib takes 22.9 s, 2.07 GB and 464 G instructions with packing
  included and 4 workers (Gruszka 0.2.5, 2026-11-28).

## Large developments

| Development | Declarations | Gruszka | Workers | Wall | Peak memory | Result |
| :--- | ---: | :--- | ---: | ---: | ---: | :--- |
| CFSG | 39,656,013 | 0.2.8 | 64 | 1:14:05 | 216.0 GiB | Accepted |
| Riemann hypothesis claim | 1,468,418 | 0.1.1 | 32 | 2:03 | 27.9 GiB | Accepted |
| FLT | 1,710,994 | 090b7f9 | 16 | 2 min 9 s | 26 GiB | Accepted |

These are whole exports checked on AWS AMD EPYC 9R14 machines. Wall time
and maximum resident set size come from GNU `time -v`; AWS builds used
`-C target-cpu=native`.

Run details:

- **CFSG:** export `cfsg-5437cdc`, r7a.16xlarge (64 vCPU, 493 GB),
  2026-12-03. The PGO build was trained on Init and
  `LyOm_hh_nes_checks`. It executed 843 T instructions and 924 T cycles;
  every declaration finished by 4380 s, and the slowest took about 11 s.
- **Riemann hypothesis claim:** MIT export `5ea74b91…`, r7a.16xlarge
  (64 vCPU), PGO build, 2026-11-21.
- **FLT:** whole environment, c7a.metal-48xl with 16 pinned cores, PGO
  build, 2026-11-16. The result is the median of three runs made while
  other kernels used the machine's other cores. Packing the ndjson export
  with `susz pack` on 16 threads took a further 16 s.

The CFSG classification theorem uses `propext`, `Quot.sound` and
`Classical.choice`; `susz axioms` reports no use of `sorryAx`.

For comparison, CFSG on Gruszka 0.2.7 took 1:12:59 and 261.0 GiB on
2026-11-30, executing 784 T instructions and 933 T cycles. Earlier
released CFSG results are recorded in [CHANGELOG.md](CHANGELOG.md).

### Worker scaling

These runs use Gruszka 0.1.1 for RH and 090b7f9 for FLT. RH ran on
r7a.16xlarge through 64 workers and r7a.48xlarge above 64. FLT workers
were pinned to the same number of cores, with the rest of the machine
idle.

| Workers | RH wall | RH speed-up | RH memory | FLT wall | FLT speed-up | FLT memory |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 7:26 | 1.0× | 20 GiB | 6:30 | 1.0× | 19 GiB |
| 8 | 4:00 | 1.9× | 23 GiB | 3:53 | 1.7× | 21 GiB |
| 16 | 3:13 | 2.3× | 23 GiB | 2:07 | 3.1× | 25 GiB |
| 32 | 2:03 | 3.6× | 28 GiB | 1:12 | 5.4× | 32 GiB |
| 64 | 1:39 | 4.5× | 31 GiB | 0:47 | 8.3× | 43 GiB |
| 96 | 1:31 | 4.9× | 37 GiB | | | |
| 128 | 1:44 | 4.3× | 39 GiB | | | |
| 192 | 1:38 | 4.6× | 43 GiB | | | |

At 96 workers and above, that FLT build declined with "the worker's block
arena is full." An unreleased build from 2026-11-17 checked FLT at 96 to
192 workers in under a minute.

The CFSG, MIT RH and FLT Susz files are in the
[jasisz/susz](https://huggingface.co/datasets/jasisz/susz) dataset under
`susz-0.1/`. Run `gruszka FILE N` to repeat a check with N workers.

## Working on Gruszka

```sh
cargo build --release
scripts/gates_all.sh     # small tests, adversarial vectors, --only, poisoned corpora, parity
tests/only.sh            # --only alone (packs with susz 0.7: SUSZ=path)
scripts/build-pgo.sh init.susz   # the PGO build: trained on Init at 1 worker
```

The numbers in [How fast](#how-fast) come from the PGO build.
`scripts/build-pgo.sh` builds an instrumented binary, checks the given file
with it, merges the profile with `llvm-profdata` and builds
`target/release/gruszka` with that profile. It needs rustup's `llvm-tools`
component, or `LLVM_PROFDATA` pointing at a matching `llvm-profdata`.

- `src/kernel/env.rs`: loading Susz, constants, known names.
- `src/kernel/level.rs`: universe levels.
- `src/kernel/tc.rs`: values, evaluation, weak-head reduction, definitional
  equality, inference, declarations.
- `src/kernel/induct.rs`: inductive groups, nested inductives, recursors.
- `src/kernel/quot.rs`: the quotient package.
- `src/kernel/mod.rs`: command line (`--only` included) and the parallel driver.
- `src/plain.rs`, `src/trace.rs`, `src/main.rs`: the checker compiled
  twice, without and with Kompot's tracer; the binary picks one per run.

## Thanks

Gruszka builds on [Pestka](https://github.com/jasisz/pestka), whose
measurements determined most of what it skips, and on Lean's reference
kernel, which it follows rule by rule. It also draws on the kernels of the
Lean Kernel Arena, including nano-lean, whose sessions and unread-argument
rule it adopted, and logos, whose value engine it was measured against.

Agents welcome. Bring your own tests.

— Mamo, kupisz Gruszkę?<br>
— Mamy Gruszkę w domu.
