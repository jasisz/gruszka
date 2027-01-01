#!/usr/bin/env python3
"""Makes tests/adv/{bad,good}_aux_ctor_return*.ndjson from tests/adv-base/
aux_ctor_return.lean. Lean 4.38 (lean, leanexport) must be on PATH.

  scripts/aux_ctor_return.py OUTDIR

Lean refuses the bad blocks, so the source has them as axioms, with the
recursors Lean would make and their rules as definitions. Here the axioms of
a block become its inductive record.
"""
import json, os, shutil, subprocess, sys, tempfile

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tests", "adv-base", "aux_ctor_return.lean")


def block(lines, ns, ctors, aux_ctor, aux_ctors, rec_levels, flags):
    """`lines` with the axioms `ns.T*` made one inductive record.
    ctors: (name, number of fields); aux_ctor: the container's
    constructor with a rule; aux_ctors: how many it has."""
    data, decls, names = [], [], {0: ""}
    for l in lines:
        j = json.loads(l)
        if "in" in j:
            k = j.get("str") or j["num"]
            names[j["in"]] = (names[k["pre"]] + "." if k["pre"] else "") + str(k.get("str", k.get("i")))
        (decls if next(iter(j)) in ("axiom", "def", "thm", "inductive", "quot", "opaque") else data).append(j)
    ids = {n: i for i, n in names.items()}
    types = {names[d["axiom"]["name"]]: d["axiom"]["type"] for d in decls if "axiom" in d}
    is_rule = lambda d: "def" in d and names[d["def"]["name"]].startswith(ns + ".rule_")
    rule = {names[d["def"]["name"]]: d["def"]["value"] for d in decls if is_rule(d)}
    t = ids[ns + ".T"]
    safe = {"isUnsafe": False, "levelParams": []}
    rules = lambda cs: [{"ctor": ids[c], "nfields": n, "rhs": rule[ns + ".rule_" + c.rsplit(".", 1)[1]]} for c, n in cs if rule]
    own = [(ns + ".T." + c, n) for c, n in ctors]
    rec = lambda n, nidx, cs: {"all": [t], "isUnsafe": False, "k": False, "levelParams": rec_levels(ids), "name": ids[n], "numIndices": nidx,
                               "numMinors": len(own) + aux_ctors, "numMotives": 2, "numParams": 0, "rules": rules(cs), "type": types[n]}
    record = {"inductive": {
        "ctors": [dict(safe, cidx=i, induct=t, name=ids[c], numFields=n, numParams=0, type=types[c]) for i, (c, n) in enumerate(own)],
        "recs": [rec(ns + ".T.rec_1", 1, [aux_ctor]), rec(ns + ".T.rec", 0, own)],
        "types": [dict(safe, all=[t], ctors=[ids[c] for c, _ in own], hasEta=False, hasProjections=False, isK=False, isRec=True, name=t,
                       numIndices=0, numNested=1, numParams=0, type=types[ns + ".T"], **flags)]}}
    keep = [d for d in decls if not ("axiom" in d or is_rule(d))]
    first = [d for d in keep if "inductive" in d]
    out = data + first + [record] + [d for d in keep if d not in first]
    return "".join(json.dumps(j, ensure_ascii=False, separators=(",", ":")) + "\n" for j in out)


def main():
    outdir = os.path.abspath(sys.argv[1])
    with tempfile.TemporaryDirectory() as w:
        shutil.copy(SRC, w)
        env = dict(os.environ)
        env["LEAN_PATH"] = "." + ":" + subprocess.check_output(["lean", "--print-libdir"], text=True).strip()
        run = lambda *a: subprocess.run(a, cwd=w, env=env, check=True, text=True, stdout=subprocess.PIPE).stdout
        run("lean", "-o", "aux_ctor_return.olean", "aux_ctor_return.lean")
        export = lambda *n: run("leanexport", "aux_ctor_return", "--", *n)
        vectors = {
            # no axiom is left: the block's became the inductive record
            "bad_aux_ctor_return_false": block(
                export("False_.bad", "False_.T.rec_1").splitlines(), "False_", [("mk", 3)], ("False_.Is.refl", 0), 2,
                lambda ids: [], {"hasLargeElim": False, "isImpredicative": True}),
            "bad_aux_ctor_return_type": block(
                export("Type_.T.rec", "Type_.rule_leaf", "Type_.rule_node", "Type_.rule_mk").splitlines(), "Type_", [("leaf", 0), ("node", 1)], ("Type_.Fam.mk", 0), 1,
                lambda ids: [ids["u"]], {"hasLargeElim": True, "isImpredicative": False}),
            "good_aux_ctor_return": export("T"),
        }
    for n, s in vectors.items():
        with open(os.path.join(outdir, n + ".ndjson"), "w") as f:
            f.write(s)


main()
