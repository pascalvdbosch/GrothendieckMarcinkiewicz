"""Build depmap.json: dependencies between the thesis's numbered statements.

Input: deps.jsonl from scripts/DepGraph.lean (every project declaration with the
project declarations its type and value use) and STATUS.md. A statement A depends
on B when a Lean declaration of A reaches a declaration of B through project
declarations that belong to no numbered statement.
"""
import json, re, sys
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent
KINDS = {"lemma": "Lemma", "theorem": "Theorem", "prop": "Proposition", "corollary": "Corollary"}
# Statements whose Lean declarations do not carry a `thesis_` name (see STATUS.md).
EXTRA = {
    "1.25": ["isGrothendieck_iff_convergent"],
    "1.26": ["IsGrothendieck.weaklySeqComplete_dual"],
    "1.28": ["IsGrothendieck.of_surjective_via_theorem_1_27", "IsGrothendieck.of_surjective"],
    "1.29": ["IsGrothendieck.of_retract_via_theorem_1_27", "IsGrothendieck.of_retract"],
    "2.12": ["PIdeal.norm_le_one_iff", "PIdeal.norm_sup"],
    "3.2": ["IsFunctionNorm.ae_lt_top_of_lt_top"],
    "3.4": ["FSp.completeSpace", "MSp.instCompleteSpace"],
    "3.8": ["distrib_anti", "distrib_eq_iSup"],
    "3.16": ["rearr_le_maxFun"],
    "3.18": ["rearr_iSup", "marcNorm_iSup"],
    "3.27": ["lintegral_rearr_add_le_of_disjoint", "MSp.norm_add_le_of_disjoint"],
    "3.31": ["weakNorm_le_marcNorm", "marcNorm_le_weakNorm"],
    "5.1": ["MSp.dualOrderContinuous", "MSp.disjointWeaklyNull"],
}
NAMES = {
    "1.15": "Eberlein–Šmulian", "1.16": "Banach–Alaoglu", "1.19": "Gantmacher", "1.22": "Goldstine",
    "1.23": "Reflexivity criteria", "1.25": "Grothendieck via sequences", "1.27": "Grothendieck ⇔ operators into c₀",
    "1.28": "Quotients", "1.29": "Complemented subspaces", "1.31": "Stonean C(K) is Grothendieck",
    "2.4": "Dini", "2.6": "Sliding hump", "2.14": "Kakutani", "2.15": "Kakutani–Bohnenblust–Nakano",
    "2.17": "ca(Σ) is an L-space", "2.19": "Riesz–Markov–Kakutani", "2.21": "Kühn", "2.24": "Grothendieck criterion",
    "2.26": "Dunford–Pettis", "2.34": "Lotz", "3.5": "Chebyshev", "3.24": "Rearrangement sup formula",
    "3.25": "Weak Lᵖ norm formula", "3.31": "Weak norm vs Marcinkiewicz norm", "4.3": "Weak Lᵖ is Grothendieck",
    "5.1": "Dual order continuity", "5.5": "Main theorem on (0,γ)", "6.4": "Measure algebra isomorphism",
    "6.8": "General σ-finite measures", "6.9": "Weak Lᵖ on σ-finite spaces", "3.17": "Subadditivity of ∫f*",
    "3.29": "Dilation bounds", "3.30": "Integral of ψ(u)/u", "3.32": "Doubling", "4.2": "Gluing a.e. isomorphisms",
    "2.33": "Disjoint extraction", "2.22": "Order continuous dual", "6.7": "Fully symmetric spaces",
}

def key(num):
    return tuple(int(x) for x in num.split("."))

def main():
    decls = {}
    for line in (LEAN / "deps.jsonl").read_text().splitlines():
        item = json.loads(line)
        decls[item["n"]] = item
    status = (LEAN / "STATUS.md").read_text().split("## Imported", 1)[0]
    rows = [l for l in status.splitlines() if l.startswith("| ") and not l.startswith("| Source") and not l.startswith("|---")]

    owner, nodes = {}, {}
    def add(num, name, kind=None):
        node = nodes.setdefault(num, {"id": num, "decls": [], "modules": set()})
        if kind:
            node["kind"] = kind
        owner[name] = num
        node["decls"].append(name)
        node["modules"].add(decls[name]["m"])
    for name in decls:
        m = re.search(r"(?:^|\.)thesis_(lemma|theorem|prop|corollary)_(\d+)_(\d+)", name)
        if m:
            add(f"{m[2]}.{m[3]}", name, KINDS[m[1]])
    by_suffix = {}
    for name in decls:
        by_suffix.setdefault(name.removeprefix("GM."), []).append(name)
    for num, names in EXTRA.items():
        for short in names:
            found = by_suffix.get(short)
            if not found or len(found) != 1:
                sys.exit(f"{num}: cannot resolve {short}: {found}")
            add(num, found[0])
    for num, node in nodes.items():
        if "kind" not in node:
            m = (re.search(rf"(Lemma|Theorem|Proposition|Corollary) {re.escape(num)}(?![\d])", status)
                 or re.search(rf"(Lemma|Theorem|Proposition|Corollary)s?[^|]*?[ ,]{re.escape(num)}\b", status))
            node["kind"] = m[1] if m else "Lemma"

    reach = {}
    def through(name):
        """Statements reached from `name` via declarations that belong to no statement."""
        if name in reach:
            return reach[name]
        reach[name] = set()
        found, stack = set(), [name]
        seen = {name}
        while stack:
            for used in decls[stack.pop()]["u"]:
                if used in owner:
                    found.add(owner[used])
                elif used not in seen:
                    seen.add(used)
                    if used in reach and used != name:
                        found |= reach[used]
                    else:
                        stack.append(used)
        reach[name] = found
        return found

    for num, node in nodes.items():
        deps, own, stack = set(), set(node["decls"]), list(node["decls"])
        while stack:
            for used in decls[stack.pop()]["u"]:
                if used in own:
                    continue
                if used in owner:
                    if owner[used] == num:
                        own.add(used); stack.append(used)
                    else:
                        deps.add(owner[used])
                else:
                    deps |= through(used) - {num}
        node["deps"] = sorted(deps, key=key)
        node["status"] = [r for r in rows if re.search(rf"(?<![\d.]){re.escape(num)}(?![\d])", r.split("|")[1])]
        node["modules"] = sorted(m.removeprefix("GrothendieckMarcinkiewicz.").replace(".", "/") for m in node["modules"])
        node["name"] = NAMES.get(num, "")
        node["chapter"] = int(num.split(".")[0])

    # Transitive reduction for drawing.
    def ancestors(num, memo={}):
        if num not in memo:
            memo[num] = set()
            for d in nodes[num]["deps"]:
                memo[num] |= {d} | ancestors(d)
        return memo[num]
    for node in nodes.values():
        node["reduced"] = [d for d in node["deps"]
                           if not any(d in ancestors(e) for e in node["deps"] if e != d)]
    out = {"nodes": [nodes[k] for k in sorted(nodes, key=key)],
           "declarations": len(decls)}
    (LEAN / "depmap.json").write_text(json.dumps(out, ensure_ascii=False, indent=1))
    edges = sum(len(n["deps"]) for n in nodes.values())
    red = sum(len(n["reduced"]) for n in nodes.values())
    print(f"{len(nodes)} statements, {edges} dependencies ({red} after transitive reduction)")

main()
