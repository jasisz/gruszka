# Changelog

## 0.4.4

**Please update: 0.4.3 accepts two crafted proofs of `False`.** No library we
know is affected: Init, Std, Cedar, Cslib, Mathlib and GRH are accepted as
before.

- The constructors of a nested occurrence (`Is T` in a type `T`) may not
  return the block as an index. 0.4.3 did not check that, and a proof of
  `False` without axioms passed (#50).
- `outParam`, `semiOutParam`, `optParam` and `autoParam` were dropped from a
  binder's type by name alone. An export that defines one of them as something
  else could prove `False`. The definition is checked now (#47, fixed in #49).
  Found by [@blanketsucks](https://github.com/blanketsucks).
- An inductive block without types is rejected; it was a crash (#46, fixed in
  #48). Found by [@blanketsucks](https://github.com/blanketsucks).
- A constructor's type may not use the block's own constructors, also not
  through a projection (#53).
- The constructors of a nested type are typed after its nested occurrences are
  replaced, as Lean does it. Some types that Lean rejects were accepted, and
  some valid ones rejected. We know no proof of `False` from there (#51, #54).
- A derived rule expands a structure by eta, as the recursor does. This takes
  about 22% off the Arena's two `magma-list-pair` tests (#52).

All the fixes are by Chris Lundquist
([@ChrisLundquist](https://github.com/ChrisLundquist)). Thank you!

## 0.4.3

- **Faster checking of open terms.** The checked type of an application is
  kept under its value, so an equal application met again, through another
  term, is not checked again. Mathlib takes 4.5% fewer cycles at 8 workers,
  the ERH and GRH proofs 7%; CFSG is about the same.
- A file whose level lists pass 2^30 words (4 GB) is declined. Past that two
  lists had one name, and constants at different levels could be taken for
  equal. Found by reading the code; no known export comes near the limit.
- `gruszka --version` (or `-V`) prints the version. Asked for by Markus
  Pattung ([@shaivsaga](https://github.com/shaivsaga)).

All of CFSG was checked again before this release, and is accepted.

## 0.4.2

An export that declares the anonymous name is declined, no longer rejected:
Lean accepts such a declaration, and Susz cannot hold it (susz 0.8.1). Every
other verdict is as in 0.4.1.

## 0.4.1

Soundness fix, please update: 0.4.0 and 0.3.8 accept proofs of `False`
without axioms. Found by [@lsb](https://github.com/lsb) (Arena
[#541](https://github.com/leanprover/lean-kernel-arena/pull/541)), thank you!

Binders of one type that are never open together share a variable. In three
places the variable was released while a type or value that mentions it was
still to be reduced. If that reduction opened a binder (rule K compares
terms), both binders had one variable, so `fun _ => x` was found equal to
`fun y => y`.

- The type of a Pi's body, and of a function type's body when only its sort
  is asked for, is reduced to a sort before the variable is released (both
  found by lsb).
- A reduction nested past 8192 others is put off until the ones around it
  are unwound, their binders released. No binder now opens with an existing
  variable while it is worked out.
- Debug builds assert that a variable a binder opens with does not occur in
  what is being compared.

## 0.4.0

Gruszka no longer trusts the file's prelude for Nat arithmetic, reads Lean
4.38's byte array literals, and tells nested occurrences apart as Lean does.

Many of the speedups come from Chris Lundquist
([@ChrisLundquist](https://github.com/ChrisLundquist)): thanks for PRs
#25-#29, #32, #35, #38-#40 and #42-#45, and for #30 and #31, which led to #41.

- **Nat arithmetic is validated.** Each of the 14 Nat operations is computed
  natively only after its definition in the file is checked, once per file,
  against the operation's recursion equations. A definition that fails is
  unfolded like any other. All 26 `bad-prelude` tests of the Arena are now
  rejected (15 before).
- **Byte array literals** ([lean4#16917](https://github.com/leanprover/lean4/pull/16917)):
  native `ByteArray.size` and `ByteArray.getAsNat!`, validated the same way.
- **Nested inductive types.** Two nested occurrences share an auxiliary type
  only when binder names, binder info and a `let`'s `nondep` flag agree.
  Five invalid blocks in the new vectors were accepted and five valid ones
  rejected before. No proof of `False` from any of these is known.
- **A stall fixed:** at random, one GRH declaration could do the same work
  twice over and over (GRH compact 7 s, sometimes 127 s).
- The file is read with susz 0.8, which keeps `nondep`. Files packed by
  earlier versions still read.

A neutral application of two arguments is first looked for right after its
younger argument, without touching the spine table (#45), and a word of a
shifted Nat literal is read without the shifted copy (#44). Together, on AWS r8a.4xlarge with 4 workers, against main just
before them:

| Corpus | Wall | Cycles | Peak memory |
| :--- | ---: | ---: | ---: |
| CFSG totalC | -46.1% | -46.1% | -23.5% |
| CFSG MatCert | -22.5% | -22.6% | -3.1% |
| CFSG j3syl | -19.2% | -19.5% | -7.4% |

Mathlib, FLT, ERH, GRH and RH stay within 2% there.

The whole CFSG export (5437cdc, 39.7 M declarations) is accepted in 1:07:34
with 64 workers on AWS r7a.16xlarge (0.3.7: 1:11:59) at 204 GiB (213 GiB),
measured without the last item on nested types. Verdicts unchanged on every
gate apart from the fixes above (tests/adv 647 vectors, 396 Arena tests,
--only, parity).

## 0.3.8

Nested inductive types are checked as Lean checks them. The new Arena
tests by [@lsb](https://github.com/lsb) showed that Gruszka
accepted a nested occurrence whose auxiliary type mentions the block
(`other/nested-index-type-param`); fixing it turned up four more cases.

- An auxiliary type whose type, or a constructor binder type it is closed
  over, mentions the block is rejected (Lean meets an unknown constant
  there).
- Every occurrence of the block in a constructor type, nested arguments
  included, must be applied to the block's parameters (`J (T (J A))` was
  accepted).
- A parameter at the head of an application is scanned as the application
  it stands for (`J Fam T` hid a nested occurrence).
- A nested argument a parameter stands for is scanned whatever its value, a
  Pi included (`List (Nat → List T)` was rejected).
- A constructor that names another constructor only in nested arguments is
  checked once the block is declared (`Phantom T T.base` was rejected).

No proof of `False` from any of these is known. Mathlib with 8 workers on
Apple M2 Max: 8.00 s → 8.05 s (noise), peak memory unchanged. Verdicts
unchanged on every gate (tests/adv 497 vectors, small tests, --only,
parity); all tests of Arena PRs #473–#479 give the expected verdict.

## 0.3.7

The first release with outside contributions: thanks to Chris Lundquist
([@ChrisLundquist](https://github.com/ChrisLundquist)) for PRs #10, #11, #13,
#14 and #15.

- A memo of inferred term types (#15) and a cache of frequent application
  nodes: an RH declaration that took 29 s now takes 9 s.
- Nat multiplication over sparse runs of digits and remainders modulo a
  shifted run of ones in one pass (#13): the CFSG Nat certificates take
  8 to 13% fewer cycles.
- Projections and eliminations appended to a neutral in one lookup (#14).
- Test gates fail on missing inputs and empty test directories (#11), and
  the Samply reporter counts all workers (#10).
- Counter wraps (#20): when a generation, region epoch or used-entry id
  counter runs out, cached facts are cleared or the plain path is taken,
  instead of a stale fact being reused. Each needs about 2^32 events.
- Nat builtins (#21): one of the 14 Nat operations is computed natively
  only when it is a safe definition of the right type, and `Nat.beq` and
  `Nat.ble` only over the built-in `Bool`. The README now states that Nat
  arithmetic is trusted and where this differs from Lean on a file with its
  own prelude.

| Corpus | Workers | Where | Wall | Cycles | Peak memory |
| :--- | ---: | :--- | ---: | ---: | ---: |
| RH heq slice | 8 | Apple M2 Max | 29.0 s → 9.0 s | -54% | 3.3 GB → 0.76 GB |
| FLT | 8 | Apple M2 Max | 117 s → 93 s | -18% | 10.0 GB → 7.5 GB |
| GRH compact | 8 | Apple M2 Max | -11% | -9.5% | -6% |
| CFSG Nat certificates | 4 | Apple M2 Max | +1 to -14% | -8 to -13% | about the same |
| Mathlib | 8 | Apple M2 Max, 4 ABBA pairs | -3.9% | -1.9% | about the same |
| Mathlib | 1 | Apple M2 Max, 1 pair | +5.3% | +3.9% | about the same |

The whole CFSG export (5437cdc, 39.7 M declarations) is accepted in 1:11:59
with 64 workers on AWS r7a.16xlarge (0.3.6: 1:12:20), peak RSS 219 GiB.
Verdicts unchanged on every gate (tests/adv 480 vectors, small tests,
--only, parity).

## 0.3.6

The session room follows the L2 cache one core gets: twice the cluster's L2
divided by the cores that share it. On Apple M2 that is 8 MiB, as before. On
AMD Zen 5 (1 MiB L2 per core) it is 2 MiB. On x86 with 8 workers the extra
cycles over 1 worker were loads waiting on misses that cost more, not more
misses; a smaller session makes each miss cheaper.

| Corpus | Workers | Where | Wall | Cycles | Peak memory |
| :--- | ---: | :--- | ---: | ---: | ---: |
| Mathlib | 8 | AWS r8a.4xlarge (Zen 5), 5 ABBA pairs | -4.5% | -6.5% | about the same |
| ERH | 8 | AWS r8a.4xlarge (Zen 5), 3 ABBA pairs | -2.7% | -3.3% | about the same |
| RH | 8 | AWS r8a.4xlarge (Zen 5), 2 ABBA pairs | -1.6% | -2.0% | about the same |
| Mathlib | 1 | AWS r8a.4xlarge (Zen 5), 3 ABBA pairs | -2.4% | -2.4% | about the same |
| Mathlib | 8 | Apple M2 Max | same | same | same |

The whole CFSG export (5437cdc, 39.7 M declarations) is accepted in 1:12:20
with 64 workers on AWS r7a.16xlarge (0.2.8: 1:14:05). Verdicts unchanged on
every gate (tests/adv 416 vectors, small tests, --only).

## 0.3.5

Less building in the type checker. A checked application prefix is
remembered, and a later application with that prefix resumes from its Pi.
The freshly inferred argument type is tried as the neutral value of the
domain before any argument array is built (on Mathlib 76.6 M of 125 M
canonicalizations ended at an existing id). Applications with a visible
constant or an already neutral variable at the head are built as neutral
spines directly. Pairs of variable arguments are compared in place while
walking the spine.

| Corpus | Workers | Where | Wall | Cycles | Peak memory |
| :--- | ---: | :--- | ---: | ---: | ---: |
| Mathlib | 4 | Apple M2 Pro, 4 ABBA pairs | -3.3% | -3.5% | about the same |
| CSLib | 4 | Apple M2 Pro, 4 ABBA pairs | -3.1% | -3.5% | about the same |
| Init | 4 | Apple M2 Pro, 6 ABBA pairs | -3.9% | -4.7% | -1.4% |
| Std | 4 | Apple M2 Pro, 6 ABBA pairs | -4.2% | -4.5% | about the same |
| RH-walls3 | 4 | Apple M2 Pro, 4 ABBA pairs | -2.4% | -1.7% | about the same |
| RH-heq | 4 | Apple M2 Pro, quiet machine, 5 + 5 runs | same (one 23 s declaration) | -0.7% | about the same |

Mathlib instructions -5.0%. Verdicts unchanged on every gate (tests/adv
416 vectors with 1 and 4 workers, unit and integration tests).

## 0.3.4

Inference results are reused under another environment whose used entries
agree. The canonical-application memo and the inference memo were keyed by
(term, environment, levels); now by (term, levels), and a hit under a
different environment is taken when every environment position the term
reads (its used mask, exact up to 63 entries) holds the same value id. A
HOLE or a range past 63 is a miss. This is the rule `infer_u` and `prune`
already use, applied to two more tables. On Mathlib 59.9 M of 186.9 M misses
of the canonical-application memo were such entries. Susz 0.7.1 (a faster
reader: names whose first child sits right after them are not hashed).

| Corpus | Workers | Where | Wall | Cycles / CPU | Peak memory |
| :--- | ---: | :--- | ---: | ---: | ---: |
| Mathlib | 4 | Linux c6i.8xlarge, 2 ABBA pairs | -4.0% | CPU -4.3% | +0.3% |
| RH (full) | 6 | Apple M2 Pro, PGO, ABBA | -4.8% | -3.6% | about the same |

Verdicts unchanged on every gate (tests/adv 416 vectors in five modes, full
RH accepted). A Mathlib audit build recomputed every cross-environment hit
(455 M): 0 mismatches.

## 0.3.3

One package: `cargo install gruszka` has both kernels again; checker
unchanged. From 0.3.0 the checker was compiled twice, without and with
Kompot's tracer, by two path crates (kernels/plain and kernels/trace)
that could not be published, so crates.io stayed at 0.2.8. Now the one
package compiles the checker source (src/kernel) twice as two modules,
`gruszka::plain` and `gruszka::trace`; each copy fixes tracing when it is
compiled (a constant, and macros in place of `cfg(gruszka_trace)`), so
the plain copy has no test of tracing on its paths, as before. Verdicts
are the same on every gate. The binary is 3.9% smaller (one copy of the
generic code the two crates both instantiated).

Interleaved pairs against 0.3.2 (PGO, Apple M2 Pro, medians; the machine
was not idle, so differences under about 2% are noise):

| Corpus | Workers | Pairs | Instructions | Cycles | Wall | Peak memory |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| taylor | 1 | 8 | unchanged | +1.2% | +1.6% (0.64 s) | unchanged |
| cedar | 1 | 6 | unchanged | +0.1% | +0.1% | unchanged |
| Mathlib | 4 | 6 | -0.1% | +0.9% | +1.6% | unchanged |
| Mathlib | 1 | 4 | -0.3% | -5.2% | -8.2% | unchanged |

## 0.3.2

A shift-free inference table. Lean repeats a subterm at other binder
depths with its loose variables shifted, which makes it another term for
the inference caches. Check-mode inference is now also kept under a
signature of the term that does not see the shift; a hit is used only
after the stored term is found to be this one shifted, and a cost model
per declaration turns the table off while those walks cost more than the
hits save. Measured on an Apple M2 Pro, interleaved pairs against 0.3.1:

| Corpus | Workers | Cycles | Wall | Peak memory |
| :--- | ---: | ---: | ---: | ---: |
| Mathlib | 4 | -1.1% | -1.3% | unchanged |
| taylor, cedar, cslib, etale | 1 | -1.4% to -4.0% | -2% to -3% | unchanged |
| RH | 8 | +0.7% | -0.7% | unchanged |

susz 0.7.0, which always writes INDEX: ndjson input is packed with it, and
`scripts/arena-run` no longer passes `--no-index`, which susz 0.7 removed.
A Susz file without INDEX is still checked in full and declined by
`--only`, as before.

## 0.3.1

A literal is a use of `Nat` (`String`), checked like a written one. Before,
the type of `0` was the constant `Nat` found by name, so an export with
`unsafe def Nat : Prop := False` got `theorem bad : False := 0` accepted
(#5, found by Mrmaxmeier with differential fuzzing). Now the type of a
literal must be declared before (else `unknown constant`), pass the same
safety check as a written constant, and be the built-in inductive; when
`Nat` is not the built-in, the Nat operations are ordinary constants.
Exports with the genuine prelude are not affected: Mathlib at 8 workers
436 G instructions and 1.8 GiB, as 0.3.0.

## 0.3.0

Pears kept from last year's harvest.

Kompot: after a small change to a project, a check can skip what did not
change. `--brew K` writes what each declaration's check read, `susz kompot
carry` (susz 0.6.0) carries it to the new export, and `--drink K` checks
the rest and a random sample of what carried, with a trap on reads outside
what it read before (README, "Checking again with Kompot"). On the u52
slice of CFSG, 5437cdc to 965a077, 89.5% carried and the check took 1.3 G
instructions instead of 207 G. A plain run has no tracer and is unchanged:
Mathlib at 8 workers takes 434 G instructions, 8.1-8.7 s and 1.75 GiB, as 0.2.8 did (M2 Pro, six interleaved runs each).

- Only nested races keep a race's debt: K and M that lost a nested race on
  a pair of heads leave that pair's later races to R until the worker has
  worked as much again. CFSG's max3 at 1 worker 71.7 -> 19.8 G
  instructions. A declaration declined after a sit-out is tried again
  without debts, so verdicts are never worse than without them.
- susz 0.6.0 from crates.io.

## 0.2.8

45 GiB less pear.

The whole CFSG export checks in 1:14:05 with 64 workers on r7a.16xlarge,
peaking at 216.0 GiB. 0.2.7 took 1:12:59 and 261.0 GiB. 0.2.8 executes
843 T instructions and 924 T cycles (0.2.7: 784 T, 933 T). Every
declaration finishes by 4380 s; the slowest takes about 11 s.

On M2 Pro, against 0.2.7, checks that benefit from derived rules use fewer
instructions: lrat04 52.9 -> 45.4 G, lrat05 241.4 -> 217.7 G, php5 14.0 ->
12.0 G, CFSG's LComm certificates 45.3 -> 38.6 G, ch40261_j3 72.7 -> 58.9 G
and KernelMGen 150.2 -> 137.2 G. lrat05 also uses 4920 -> 4324 MiB, and
LComm 767 -> 516 MiB. McertP_Ly uses 183.8 -> 187.8 G instructions, but
takes 13.1 -> 12.4 s and 3987 -> 3303 MiB. MatCert_J4Fix is +0.4% in
instructions. Mathlib, FLT, ERH and the Riemann hypothesis claim are within
0.1% in instructions; GRH is within 0.2%. Verdicts are unchanged.

- Derived rules may now stop at a Nat operation over their own variables.
  0.2.7 left this off because a split parameter looked the same as a
  constructor application rebuilt by the rule body, making MatCert_J4Fix
  17% more expensive. The parameter is now passed as a thunk forced to its
  constructor, so the two cases remain distinct.
- A Nat operation is a leaf of a derived rule only when it heads the form.
  Stopping at one under a recursor saved no work and repeatedly fired the
  caller's states. In an earlier candidate, this made ch40261_j3 take about
  4600 s of the full CFSG run.
- Big Nat literals are indexed by a key sampled from their limbs. If two
  sampled keys collide, both literals are now kept under hashes of all
  their limbs. CFSG's 6000-bit numbers collided, and rebuilding the evicted
  literals cost ch40261_j3 most of its time.
- Region checkpoints now count the bytes of big literals found again, not
  only new literals. Regions therefore take checkpoints as often as before;
  ch40261_j3 at 1 worker peaks at 456 MiB instead of 568 MiB.

## 0.2.7

Pears are picked whichever way ripens first.

The whole CFSG export checks again in its time, and faster: 1:12:59 and
261.0 GiB at 64 workers on r7a.16xlarge (0.2.0: 1:25:28, 275.8 GiB; 0.2.1
to 0.2.6 spent 20-50 min each on `j3SylOK_true` and `max3Chk_eq`).
Kernel computations over lists and arrays are 30-40% cheaper: LRAT proof
checks and pigeonhole certificates (exports of nitrolean's kernel-compute
benchmark) lrat04 80.5 -> 52.9 G instructions, lrat05 382 -> 242 G and
5.3 -> 4.9 GB, php5 23.5 -> 14.1 G; CFSG certificates McertP_Ly 325 ->
184 G, MatCert_J4Fix 4640 -> 4497 G (M2 Pro, against the same tree
without the rule changes). Mathlib, GRH, ERH, FLT and the Riemann
hypothesis claim within 1% of 0.2.6 in instructions; verdicts unchanged.

- Milestone 62's cut (0.2.1: a common head's arguments got half of what
  a round of R had left) is off. Instead, in a resumed round of R,
  comparing a common regular head's arguments races unfolding both sides
  under doubling allowances; only the side that decided last is kept per
  head. u52ne_f_normK keeps its 0.2.1 gain (18 -> 7 s at 4 workers), and
  `j3SylOK_true` and `max3Chk_eq` take seconds again.
- Derived rules split a structure's recursor (`Fin.rec`) by forcing, as
  its rule does: a list walk is one fire per cell.
- A rule template node reached twice is made once per fire (a leaf
  `x + x` was two copies, exponential in the recursion's depth).
- Iota applies a first-order rule as its body, without walking its
  lambdas.
- Spines hash their head in one multiply; a term reading its whole
  environment skips the used-entries table; a one-entry environment is
  recorded by its value's id (Mathlib w1 cycles -1.5%).
- Workers default to physical cores, SMT siblings counted once (RH at
  64 cores: 124 s at 64 workers, 133 s at 128).
- `scripts/build-pgo.sh` gives the same binary for the same tree.

## 0.2.6

Pears from one branch are kept together.

Faster where the cache is the limit, verdicts and memory unchanged. On an
M2 Pro at 8 workers against 0.2.5: CFSG certificates McertP_Ly 43.6 ->
29.4 s (-33%) and McertP_HN 66.8 -> 47.7 s (-29%), matG_sU and orderOf_wT
-10%, MatCert_J4Fix -7%, invol -5%, GRH -3%, mathlib 9.0 -> 8.65 s (-3%),
FLT -2%, the Riemann hypothesis claim and mathlib at 1 worker unchanged.
Instructions change by -2..+2%: the time saved is cache misses. On x86
(Sapphire Rapids, 2 MB of L2 per core) McertP_Ly -24%, matG_sU -10%,
mathlib -4%. (M2: two alternating comparisons multiplied, 0.2.5 against the
other four changes below, and those against the first-value record.)

- An environment's first child is recorded beside it, not in the env_map
  hash map: 70% of new environments on mathlib are a parent's first.
- The first closure or thunk value on an environment shares that record,
  not the hash-consing table: on a CFSG certificate all but 0.04% of
  those values are the first on their environment.
- Session tables are emptied by the slots written, not filled whole.
- The direct-mapped caches are sized each session to the L2 a worker
  gets (its cluster's L2 over the workers active in it), so workers on
  the tail get bigger ones. Every entry keeps its whole key: the size
  changes hits, never an answer.
- Inference looks up the exact term, environment and levels in a small
  direct-mapped front before its hash map.

## 0.2.5

27% less pear.

Less memory, verdicts unchanged. Peak memory on mathlib at 4 workers
2.10 -> 1.54 GB (macOS footprint; Linux x86 RSS 2.43 -> 1.66 GiB), on FLT
at 8 workers 11.9 -> 8.2-9.0 GB; instructions within +0.3%, time the same
or lower. Nat-heavy CFSG certificates check 2.5x faster.

- The used mask of a term (the loose variables it reads) lives in its
  node. It had a column of its own, 8 bytes per term besides the 16-byte
  node (mathlib's environment: 289 MiB). A mask with no bit past 30 is the
  node's third word, for every kind, so reading it is still one load; a
  wider one is kept aside, and equal wide masks of nearby terms share one
  entry (FLT: 67.8 M wide masks, 5.9 M distinct). The payloads that word
  held went into fields their kinds did not use. Mathlib -13%, FLT -10%.
- The facts "this closed term was checked in an earlier declaration" are
  kept in a table of the facts written, not in a word per environment
  term: mathlib wrote 2.2 M of 37.9 M words but touched 99.5% of the pages
  (303 MiB). The table is shared by the workers without locks, a slot's
  key is claimed once and its fact is one word, so no worker can read
  another term's fact; a fact with no room is a miss, as before.
  Mathlib -13%, FLT -7%.
- A long Nat with few nonzero digits is multiplied by those digits. The
  library's long multiplication goes over every digit of the long factor
  once per digit of the short one, zeros included; CFSG's bit-sliced
  tables multiply 609 kbit numbers with ~200 nonzero digits by 16-digit
  ones (LyOm 348 -> 142 G instructions, Fi24P7 206 -> 82 G).
- Projections of one structure share one eliminator however many records
  its name has in the export. Two records of `PProd` made `b.1` through
  one and `b.1` through the other different, and a valid export was
  rejected (official accepts it).
- The unread `all` lists of definitions, theorems and opaques are not
  kept, and the reader's second copy of the proof block list is freed.

## 0.2.4

Soundness fixes, found by an audit of the premises of every shortcut
against the official Lean kernel (4.35 and pre-release 55bd690). Two
hand-made exports could get a closed proof of `False`, without axioms,
accepted by 0.2.3; Lean's own kernel rejects both, so no export of a
real Lean build can contain them, and no result checked from one is
affected. Verdicts on both Arenas' tests are unchanged; on mathlib at
4 workers instructions (+0.05%), time and memory are unchanged.

- Nat operations with universe levels unfold. The kernel computes on
  literals only `Nat.add`, `Nat.sub`, ... as constants with no levels
  (`mk_constant(Nat.add)`); Gruszka recognised them by name, so with a
  `Nat.add.{u}` defined otherwise `Nat.add.{0} 0 0` was computed natively
  and `False` was proved. This covered whnf, lazy delta, the bits fusion
  of `shiftRight` and the ground machine; a row gets a native operation
  now only when its declaration has no universe parameters.
- `Nat.zero` and `Nat.succ` with universe levels are constructors, not
  literals: with `inductive Nat.{v}`, `Nat.zero.{0}` was read as the
  literal 0, which proved `False` together with an unlevelled `Nat.add`.
- A nested occurrence counts only where it is in the syntax, as Lean's
  `elim_nested_inductive` replaces it before checking positivity: a
  field whose whnf only reveals the nested type (`(fun x => L x) T`,
  through a definition or a `let`) is rejected. It was accepted.
- Levels are compared term by term (a max of guarded terms): the cases
  of independent `imax`es add up instead of multiplying. Twenty
  independent triples (the beta's `109_levelImaxNested` twenty times
  under one `max`) ran past 20 s; they take milliseconds.
- A cut made in a round of the R strategy belongs to the step that made
  it: a lazy delta loop nested in the unfolding (through a K recursor's
  check) took it, and a valid file was rejected.

## 0.2.3

Soundness fixes, found by our own conformance testing against the official
Lean kernel (pre-release 55bd690). Two hand-made exports could get a closed
proof of `False`, without axioms, accepted by 0.2.2; Lean's own kernel
rejects both, so no export of a real Lean build can contain them, and no
result checked from one is affected. Verdicts, instructions, time and
memory on Init are unchanged.

- A definition is taken as a `casesOn` only when each minor wrapper binds
  exactly the arguments the recursor's rule passes it: the fields and one
  induction hypothesis per recursive field. Before, at least as many
  lambdas as fields were enough, so a wrapper that left the hypotheses to
  the minor (`fun motive t z s => Nat.rec motive z (fun n => s n) t`) was
  reduced as if they were dropped, which proved `0 = 1` with the standard
  prelude. Valid exports of that shape, rejected before, are accepted.
- `Nat.log2` unfolds from its definition. It was computed natively by its
  name, which the official kernel does not do (its built-ins are
  `Nat.succ` and the 14 binary operations), so with `Nat.log2` defined
  otherwise in the export a proof of `False` was accepted.
- A nested inductive whose container's parameter is a function type
  (`inductive T | mk : List (Nat → T) → T`) is reflexive, as Lean computes
  it on the auxiliary constructors after instantiating them; it was
  rejected with "isRec / isReflexive do not match the declaration".
- Undeclared universe parameters are looked for once per level node: on a
  level built as a DAG the walk was exponential (a 2.8 KB export took more
  than 20 s).
- README: a full check type-checks unsafe and partial declarations in an
  arena of their own; the sentence saying they are skipped was about
  `--only`.

## 0.2.2

Passes lean-kernel-arena-beta: all 213 good and 137 bad tests, exported by
Lean `pr-release-16595-55bd690` (the kernel renovation, lean4#16595), Init
and Std included. 0.2.1 could not read most of them: their inductive types
no longer carry `isReflexive`, and susz 0.4.0 refused to pack them. The
renovation tests that are ahead of that toolchain pass too. At 4 workers
on Init, Std, mathlib and the CFSG slices LyOm, run349 and run124, the
verdicts are the same as 0.2.1's, instructions and ticks are within +0.5%
(mathlib +0.36% instructions, +0.73% ticks), and peak memory differs by
less than the spread between two runs of the same build.

Changes:

- Reads susz 0.5.0 files whose inductive blocks do not carry `isReflexive`
  (Susz kind 8, the NOREFL section). Gruszka computes isReflexive as before
  and compares it with the file only where the file gives it.
- `Quot` may be declared in `Sort (max 1 u)` (lean4#15023), so that a
  quotient of a proposition is a type, as well as in `Sort u` as before.
  Proof irrelevance follows the declared type.
- Complete level comparison: levels are equal (or `≥`) when they are for
  every assignment of the parameters. When Lean's normal forms differ and
  an `imax` is left, the parameters that decide it are split on (`p = 0`
  and `p = p' + 1`), with a memo, ticking at every step. A normal form no
  longer keeps an `imax` that became a `max`.
- Eta for partial applications: a constructor of a structure missing
  fields (lean4#15373), and a recursor of a structure or with rule K that
  stops at or before its major premise (lean4#15374), are compared by
  applying both sides to a new variable.
- Unit-like types (lean4#15372): a structure with eta whose fields are all
  proofs or of unit-like types, or a function type into one. Any two of its
  elements are definitionally equal.

## 0.2.1

Six of the seven slowest CFSG declarations of the 0.2.0 run are checked in
well under a second. Times are for each declaration's slice of the CFSG
export, one worker, Apple M2 Pro, release build; the 0.2.0 column is from
the full run on r7a.16xlarge with 64 workers.

| declaration | 0.2.0 (AWS, 64 workers) | 0.2.1 (M2, 1 worker) |
| --- | ---: | ---: |
| `bound_of` | 943 s | 0.58 s |
| `covHA_sound` | 179 s | 0.58 s |
| `tits_star_check_0` | 85 s | 0.58 s |
| `piv_eq` | 82 s | 0.58 s |
| `cnt_ok` | 68.5 s | 0.57 s |
| `u52ne_f_normK` | 52 s | 0.57 s |
| `e6SimpleCheck` | 196 s | 69.5 s (unchanged) |

Init, Std, mathlib and the CFSG slices used as corpora stay within 1% in
instructions and memory. The whole of CFSG has not been rerun with 0.2.1.

Changes:

- The meeting race (M) takes the steps of its two sides in turn, each
  within a budget that doubles when it runs out (milestone 61). A side
  whose first step is a whole computation (`Bool.and` over a `List.all`
  under a binder) no longer keeps the other side, which meets it in one
  step, from moving.
- Delta in a round (R) gives the arguments of a pair it comes to with the
  same head half of what is left of the round (milestone 62). Past that it
  unfolds both sides, and the next, twice as long, round tries the
  arguments first again. The pair the race was started on keeps Lean's
  order.
- In the `knobs` build only: counters for work redone after region
  rollbacks and variants of keeping region results (`SK_REDO_CLASS`,
  `SK_REGION_FRONT=3/4`). No rule passed the thresholds for
  `e6SimpleCheck`; see milestone 63 in docs/architecture.md.

## 0.2.0

Checks all of CFSG (`cfsg-5437cdc.susz`, 39,656,013 declarations) on
AWS r7a.16xlarge (AMD EPYC 9R14, 64 vCPU, 493 GB), 64 workers, PGO trained
on Init, `-C target-cpu=native`: accepted, wall 1:25:28, peak RSS
275.8 GiB, CPU time (user + sys) 319,930 s (88.9 h), no swap. Axioms used:
`propext`, `Classical.choice`, `Quot.sound` (`sorryAx` unused).

Gruszka 0.1.1 on r7a.8xlarge with 32 workers took 3:11:28, 183.7 GiB and
362,793 s of CPU time. 0.2.0 uses 12% less CPU time and is 2.24× faster
on twice the workers; its peak memory is 50% higher, because each worker
keeps its own arenas. All 64 workers stayed busy until about 30 s before
the end. The slowest declaration,
`CertificateChecks.KernelSpor.SuzMcF.bound_of`, took about 943 s.

Changes:

- Lean kernel renovation (lean4export 3.2, lean4#16595): the five
  inductive flags (impredicative, K, projections, eta, large elimination)
  are checked by Lean's new rules and then used by recursors, projections,
  structure eta and iota. Exports without the flags are checked by the old
  rules, as before; a file mixing flagged and unflagged blocks is rejected.
- Susz 0.4.0 (reads the flagged blocks), from crates.io.
- Nat multiplication is done whole by the bignum library instead of a
  loop of Gruszka's own for a short factor (CFSG slice run124, 4 workers:
  −38.8% instructions, peak memory +7%).
- The spine table (milestone 56) and the frame table (milestone 58) move
  their entries by tag when they grow, without rehashing the values.
- On Linux, reserved ranges ask for transparent huge pages (fewer page
  walks on large certificates).
- Derived rules: a definition unfolded often in a session gets a rule per
  constructor form, so a step down a list is one rule, not four
  unfoldings.
- Inside a region, whnf loop states made of older values keep the loop's
  result through a rollback, so repeated lookups into a large list are not
  walked again.
- Fix: a theorem's proof block decoded inside a region keeps its literals
  after the region is rolled back (a valid file could be declined).
- Measured and off by default, in the `knobs` build only: `SK_NAT_IDENT=1`
  (operations whose result is an operand return it) and `SK_NAT_BITS=1`
  (bits of an unforced shift read from the digits).

## 0.1.x

Releases before 0.2.0 are the tags `v0.1.1` and `v0.1.2`.
