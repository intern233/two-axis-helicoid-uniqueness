#!/usr/bin/env python3
"""Read-only, standard-library consistency checks for the paired arXiv paper and its Lean index.

Checks source text, recorded provenance, and selected links. Does not compile Lean
or certify the mathematical interpretation of a proposition.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

TEX = "paper/two-axis-helicoid-uniqueness.tex"
PDF = "paper/two-axis-helicoid-uniqueness.pdf"
BASE = "f78801ce00b93cae6f07c1b9ba3ad9e93ea16692"
HISTORICAL_RECEIPT = "docs/arxiv-validation-2026-12-03.json"
HISTORICAL_RECEIPT_SHA = "a01ae20bf5fb1feaf9443c4b95cbfc3bc267d7f85ddef6543ce74cfe4115ad81"
PAIRED_RECEIPT = "docs/arxiv-validation-2026-12-04.json"
BASE_HASH = {
    TEX: "f0e670ec1be6e8b67b1d2daf772e3917f1c9c1d804ec7737e20af5b57198c3eb",
    PDF: "3ee776b00c0b24d24a8f77f2697ffbaa8842941721fe00dee443d3b89b28551c",
}
# Computed from the baseline's 73 table rows, in order, using joined_hash below.
BASE_COLUMNS = "ca04bb3bd0cf7fcb0026bf4df78af54093eff6c6363fc5573d38ea4be770f9b2"
BASE_STATEMENTS = "8b23b3f3cfcf7e4ed7cfeaac2f848afcca36f81c56450aa899e5638dcde42892"
BASE_LINES = "0e87718473313a3b511b0efaab1043f4707c1625d0540c6852bda94b08c4adf5"
BASE_RELATIONS = "9e01be6068f2e4e4b62db9388773e47295b6214458e58f6c6d987c29739ae982"
STATUS_COUNTS = {
    "matched": 160, "definition-matched": 23, "shared-context": 32,
    "interpretation": 1, "partial": 9, "open": 3,
}
OPEN_CLAUSES = {"1.2", "2.9(2)", "2.9(3)"}
PARTIAL_CLAUSES = {"2.9(4)", "4.5", "8.1(4)", "8.1(5)", *(f"8.2({i})" for i in range(2, 7))}
# Direct named citations in the proofs, independent of the appendix's own classification.
DIRECT = {
    "11.3": ["manuscript_ellipticF_endpoint_enclosures"],
    "11.4": ["actualPeriodAlong_positive_compact"],
    "11.5": ["actualPeriodAlong_negative_compact"],
    "11.6": ["actualPeriodAlong_deriv_lt_neg_one_middle"],
    "11.7": ["right_vertical_boundary_gt_one_twentieth", "right_rectangle_horizontal_period_lt"],
    "11.9": ["manuscript_root_endpoint_period_enclosures"],
    "11.10": ["manuscript_exact_root_abscissa"],
}
LINKS = {
    "2.8(2)": {"rhombic_weierstrassP_derivative_real_neg_of_pos", "rhombic_weierstrassP_tendsto_top"},
    "3.6(2)": {"original_graph_round_witnesses", "original_graph_round_sup_decay"},
    "7.1(2)": {"paper_axial_coefficient_imaginary", "paper_lemma_7_1_integrals"},
    "8.5(2)": {"harmonic_integer_data_has_spinor_differential", "thetaSpinorSectionMap_square",
               "paper_defprop_8_5_part_2_scalar", "paper_defprop_8_5_part_2", "paper_defprop_8_5_part_2_global"},
    "11.8": {"existsUnique_originalPeriodAlong_zero_full_domain", "actualPeriodAlong_zero_global_location",
             "originalPeriodAlong_zero_global_simple"},
}


class Invalid(ValueError):
    """A verifiable claim did not match its independent input."""


def require(condition, message):
    if not condition:
        raise Invalid(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def joined_hash(lines):
    return sha("\n".join(lines).encode())


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key: {key}")
        result[key] = value
    return result


@dataclass
class Statement:
    number: str
    kind: str
    label: str
    line: int
    end: int
    text: str


def statements(tex):
    """Read this paper's numbered theorem family and section counters from the TeX."""
    family = set(re.findall(r"(?m)^\\newtheorem\{(\w+)\}(?:\[thm\]|\{Theorem\}\[section\])", tex))
    require("thm" in family, "could not locate the theorem counter definition")
    opening = re.compile(r"^\\begin\{(" + "|".join(sorted(family)) + r")\}")
    lines = tex.splitlines()
    section = ordinal = i = 0
    result = []
    while i < len(lines):
        line = lines[i]
        if line.startswith(r"\appendix"):
            break
        if line.startswith(r"\section{"):
            section += 1
            ordinal = 0
        m = opening.match(line)
        if not m:
            i += 1
            continue
        ordinal += 1
        number = f"{section}.{ordinal}"
        kind = m[1]
        label = re.search(r"\\label\{([^}]+)\}", line)
        start = i
        endmark = r"\end{" + kind + "}"
        while i < len(lines) and lines[i].strip() != endmark:
            i += 1
        require(i < len(lines), f"{number}: missing {endmark}")
        result.append(Statement(number, kind, label[1] if label else None, start + 1,
                                i + 1, "\n".join(lines[start:i + 1])))
        i += 1
    require(section == 12 and len(result) == 92, f"expected 12 sections / 92 statements, found {section} / {len(result)}")
    return result


def clauses(s):
    """Split top-level numbered items, their common setup, and any trailing conclusion."""
    marker = r"\begin{enumerate}"
    if marker not in s.text:
        return [(s.number, "statement", s.text)]
    require(s.text.count(marker) == 1, f"{s.number}: nested enumerations need explicit handling")
    setup, tail = s.text.split(marker)
    body, conclusion = tail.split(r"\end{enumerate}")
    chunks = re.split(r"(?m)^\\item\b[ \t]*", body)
    first = chunks[0].strip()
    counter = re.fullmatch(r"\\setcounter\{enumi\}\{(-?\d+)\}", first)
    require(not first or counter, f"{s.number}: unparsed text before first item: {first!r}")
    offset = 1 + (int(counter[1]) if counter else 0)
    out = [(s.number + ":setup", "shared hypotheses / definitions", setup)]
    for i, item in enumerate(chunks[1:], offset):
        out.append((f"{s.number}({i})", f"item ({i})", item.strip()))
    conclusion = conclusion.removesuffix(r"\end{" + s.kind + "}").strip()
    if conclusion:
        out.append((s.number + ":conclusion", "unnumbered conclusion", conclusion))
    return out


def appendix(tex):
    result = []
    for line in tex.split(r"\appendix\section{", 1)[1].splitlines():
        if " & " not in line or r"\tabularnewline" not in line or r"\raggedright Statement &" in line:
            continue
        fields = line.split(" & ")
        require(len(fields) == 3 and fields[0].startswith(r"\raggedright \ref{")
                and fields[2].startswith(r"\raggedright ") and fields[2].endswith(r"\tabularnewline"),
                f"unrecognized Appendix A row: {line[:110]}")
        result.append((fields[0], fields[1], fields[2].removeprefix(r"\raggedright ").removesuffix(r"\tabularnewline")))
    require(len(result) == 73, f"Appendix A has {len(result)} data rows; expected 73")
    return result


def local_baseline(root):
    """No network, no history requirement for a source archive or a shallow clone."""
    if not shutil.which("git"):
        return None
    command = ["git", "-C", str(root)]
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1")
    probe = subprocess.run(command + ["cat-file", "-e", BASE + "^{commit}"],
                           env=env, capture_output=True)
    if probe.returncode:
        return None
    result = {}
    for path in BASE_HASH:
        blob = subprocess.run(command + ["cat-file", "blob", BASE + ":" + path],
                              env=env, capture_output=True)
        if blob.returncode:
            # A partial clone may contain the commit but not its ordinary blobs.
            return None
        require(sha(blob.stdout) == BASE_HASH[path], f"baseline Git blob hash differs: {path}")
        result[path] = blob.stdout
    return result


def appendix_check(tex, manifest, current, historic):
    rows = appendix(tex)
    label_map = {s["tex_label"]: s for s in manifest if s["tex_label"]}
    require(len(label_map) == sum(bool(s["tex_label"]) for s in manifest), "duplicate manuscript label")
    require(joined_hash(a + " & " + b for a, b, _ in rows) == BASE_COLUMNS,
            "the ordered first two columns of historical Appendix A do not match the baseline")
    baseline_rows = appendix(historic) if historic is not None else None
    old_relations = []
    changed = []
    cited = set()
    for j, (left, names_column, relation) in enumerate(rows):
        labels = re.findall(r"\\ref\{([^}]+)\}", left)
        require(labels and all(k in label_map for k in labels), f"unresolved statement label in Appendix A: {labels}")
        names = re.findall(r"\\path\{([^}]+)\}", names_column)
        hints = [label_map[k]["historical_appendix_candidates"] for k in labels]
        require(all(h is not None and h["declarations"] == names for h in hints),
                f"{labels}: historic declaration names disagree with the table")
        old = hints[0]["historical_relation"]
        require(all(h["historical_relation"] == old for h in hints), f"{labels}: inconsistent historical relations")
        if baseline_rows is not None:
            require(baseline_rows[j] == (left, names_column, old), f"{labels}: registry differs from the baseline TeX row")
        old_relations.append(old)
        if old != relation:
            changed.append("/".join(label_map[k]["number"] for k in labels))
        if relation.startswith("cited as the proof"):
            cited.update(label_map[k]["number"] for k in labels)
    require(joined_hash(old_relations) == BASE_RELATIONS, "historical Relation texts are different from their frozen baseline")
    require(cited == set(DIRECT), f"Appendix A direct-proof rows differ: {cited ^ set(DIRECT)}")
    by_number = {s.number: s for s in current}
    lines = tex.splitlines()
    for n in {*DIRECT, "11.8"}:
        s = by_number[n]
        i = s.end
        while i < len(lines) and not lines[i].strip():
            i += 1
        require(i < len(lines) and lines[i].strip() == r"\begin{proof}", f"{n}: proof does not follow statement")
        stop = next((j for j in range(i + 1, len(lines)) if lines[j].strip() == r"\end{proof}"), None)
        require(stop is not None, f"{n}: proof has no end")
        proof = "\n".join(lines[i + 1:stop])
        named = [v.replace(r"\_", "_") for v in re.findall(r"\\(?:texttt|path)\{([^}]+)\}", proof)]
        # Direct theorem citations use identifiers with underscores; data names and
        # Mathlib's 'deriv' in these proofs have none.
        names = [v for v in named if re.fullmatch(r"[A-Za-z]\w*_\w+", v)]
        require(names == DIRECT.get(n, []), f"{n}: directly cited Lean theorems are {names}")
    return changed



def declaration_lines(text):
    """Drop nested block comments, quoted strings, and line comments without changing line positions."""
    # A theorem-looking line in a doc comment or a multiline string is not a declaration.
    token = re.compile(r'/-|-/|--|\\.|"|\n')
    depth = 0
    quoted = False
    line_comment = False
    start = 0
    line = []
    lines = []
    for match in token.finditer(text):
        hit = match[0]
        if not (depth or quoted or line_comment):
            line.append(text[start:match.start()])
        if hit == '\n':
            line_comment = False
            lines.append(''.join(line))
            line = []
        elif line_comment:
            pass
        elif depth:
            if hit == '/-':
                depth += 1
            elif hit == '-/':
                depth -= 1
        elif quoted:
            if hit == '"':
                quoted = False
        elif hit == '/-':
            depth = 1
            line.append(' ')
        elif hit == '--':
            line_comment = True
        elif hit == '"':
            quoted = True
            line.append(' ')
        else:
            line.append(hit)
        start = match.end()
    if not (depth or quoted or line_comment):
        line.append(text[start:])
    lines.append(''.join(line))
    return lines

def check_sources(root, index):
    inv_bytes = (root / "source_inventory.json").read_bytes()
    require(sha(inv_bytes) == index["publication_source_inventory_sha256"], "public source_inventory.json SHA-256 mismatch")
    inventory = json.loads(inv_bytes, object_pairs_hook=unique_keys)["source_files"]
    files = {}
    known = {}
    count = 0
    for s in index["statements"]:
        for c in s["clauses"]:
            names = c["declared_names"]
            refs = c["source_references"]
            key = c["clause"]
            require(len(names) == len(set(names)), f"{key}: duplicate declared name")
            require([r["name"] for r in refs] == names, f"{key}: declared_names / source_references disagree")
            require(names or c["semantic_status"] in {"shared-context", "open"},
                    f"{key}: no source references for {c['semantic_status']} clause")
            for ref in refs:
                name, kind, rel, line = (ref[k] for k in ("name", "kind", "file", "line"))
                require(isinstance(line, int) and not isinstance(line, bool) and line > 0,
                        f"{key}: invalid line for {name}: {line}")
                require(kind in {"theorem", "def", "abbrev", "structure", "lemma", "class", "inductive"},
                        f"{key}: unexpected declaration kind {kind!r}")
                require(rel in inventory and Path(rel).suffix == ".lean", f"{key}: source absent from public inventory: {rel}")
                resolved = (root / rel).resolve()
                require(resolved.is_relative_to(root), f"{key}: source escapes checkout: {rel}")
                if rel not in files:
                    raw = resolved.read_bytes()
                    digest = sha(raw)
                    require(digest == inventory[rel]["sha256"] and len(raw) == inventory[rel]["bytes"],
                            f"actual source does not match its inventory: {rel}")
                    files[rel] = (digest, declaration_lines(raw.decode()))
                digest, lines = files[rel]
                require(digest == ref["source_sha256"], f"{key}: wrong source_sha256 for {name}")
                require(line <= len(lines), f"{key}: {rel}:{line} outside source file")
                # Anchor at the start and match entire declaration name (qualified names included).
                pattern = (r"^\s*(?:@\[[^\]\n]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|opaque)\s+)*"
                           + re.escape(kind) + r"\s+" + re.escape(name) + r"(?=\s|[:({]|$)")
                require(re.match(pattern, lines[line - 1]),
                        f"{key}: {rel}:{line} is not the declaration {kind} {name!r}")
                loc = rel, line, kind
                require(name not in known or known[name] == loc,
                        f"{key}: conflicting source locations for name {name}")
                known[name] = loc
                count += 1
    return {"referenced_files": len(files), "distinct_declarations": len(known), "source_links": count}


def check_docs(root, pair_hash, changed):
    # Count explicit numerical Relation-cell claims in either language, wherever present.
    count_patterns = [
        r"(?i)(\d+)\s+(?:Appendix A\s+)?[^\w\s]?Relation[^\w\s]?\s+cells\b",
        r"(\d+)\s*处(?:右栏)?\s*[^\w\s]?Relation",
    ]
    scope_reports = ("docs/ARXIV_SCOPE.md", "docs/ARXIV_SCOPE.zh-CN.md")
    count_mentions = 0
    for name in (*scope_reports, "README.md", "README.zh-CN.md"):
        doc = (root / name).read_text(encoding="utf-8")
        if name in scope_reports:
            for path, digest in pair_hash.items():
                printed = [line for line in doc.splitlines() if path in line
                           and re.search(r"\b[0-9a-f]{64}\b", line)
                           and not re.search(r"historical pairing|earlier pairing|历史配对|旧版配对", line, re.I)]
                if printed:
                    require(all(digest in line for line in printed),
                            f"{name}: paired SHA-256 for {path} attributed to the wrong file/version")
                else:
                    require("paper-alignment.json" in doc and
                            re.search(r"paired|配套|配对", doc, re.I),
                            f"{name}: current manuscript pair has no hash or registry reference")
            for path, digest in BASE_HASH.items():
                require(any(digest in line and ("baseline" in line.lower() or "基线" in line) for line in doc.splitlines()),
                        f"{name}: baseline SHA-256 for {path} missing or mismatched")
        for pattern in count_patterns:
            for value in re.findall(pattern, doc):
                count_mentions += 1
                require(int(value) == changed, f"{name}: claims {value} modified Relation cells; found {changed}")
    return count_mentions


def check_historical_names(root, baseline):
    """Match the kernel gate's fully qualified name list to the original printed names."""
    gate = (root / "tools/CheckArxivPaperScope.lean").read_text(encoding="utf-8")
    names = []
    for group, size in (("project", 204), ("mathlib", 2)):
        block = re.search(r"let " + group + r" : Array Name := #\[(.*?)\n  \]", gate, re.S)
        require(block is not None, f"historical {group} citation list missing")
        group_names = re.findall(r"(?m)^    `([\w.']+),?$", block[1])
        require(len(group_names) == size, f"wrong number of historical {group} names")
        names.extend(group_names)
    require(joined_hash(sorted(names)) == "a6133a81f8646ca9f96294ac68cb5a48fcd0c6ee8b719005a8702f34b2eb968b",
            "kernel lookup does not match the historical citation set")
    if baseline is not None:
        printed = set()
        for macro, raw in re.findall(r"\\(path|texttt)\{((?:[^{}]|\{[^{}]*\})*)\}", baseline):
            clean = re.sub(r"\\allowbreak\s*", "", raw.replace(r"\_", "_"))
            if macro == "path" or clean == "e5d5b1de":
                printed.add(clean)
            else:
                printed.update(re.findall(r"[A-Za-z][A-Za-z0-9_'.]*", clean))
        printed -= {"z", "a", "j", "v", "f", "t", "e5d5b1de", "TwoAxisHelicoid/"}
        aliases = {name.removeprefix("TwoAxisHelicoid.").removeprefix("PeriodHypotheses.")
                   for name in names}
        require(printed == aliases, "historical names in the baseline paper differ from the kernel lookup")
    return len(names)


def check_receipts(root, pair_hash, paired_metadata, required):
    # A build must be able to run before creating its own new receipt.
    # The frozen historical receipt can never stand in for the current one.
    require(sha((root / HISTORICAL_RECEIPT).read_bytes()) == HISTORICAL_RECEIPT_SHA,
            "the frozen 2026-12-03 historical verification receipt changed")
    receipt_file = root / PAIRED_RECEIPT
    if not receipt_file.is_file():
        require(not required, "current paired receipt unavailable: " + PAIRED_RECEIPT)
        return "current receipt not yet present; historical receipt retained separately"
    receipt = json.loads(receipt_file.read_bytes(), object_pairs_hook=unique_keys)
    paired = receipt["paired_manuscript"]
    for ext, path in (("tex", TEX), ("pdf", PDF)):
        require(paired[ext + "_sha256"] == pair_hash[path],
                f"current paired receipt records the wrong {ext.upper()} digest")
    require(receipt["commit"] == receipt["verified_lean_code_commit"] == paired_metadata["verified_lean_code_commit"],
            "current receipt and registry identify different proof commits")
    require(receipt["paired_manuscript"]["pdf_pages"] == paired_metadata["pdf_pages"],
            "the PDF page counts in the registry and current receipt differ")
    for field, filename in (("source_inventory_sha256", "source_inventory.json"),
                            ("audit_inventory_sha256", "tools/audit-module-inventory.json")):
        require(receipt[field] == sha((root / filename).read_bytes()),
                f"current receipt does not match {filename}")
    require(receipt["alignment_registry_sha256"] == sha((root / "docs/paper-alignment.json").read_bytes()),
            "current receipt has a different clause registry")
    build = receipt["build_summary"]
    require(build["module_count"] == build["completed"] == build["built"] + build["reused"] == 12660
            and build["failed"] == build["blocked"] == 0, "incomplete build in current receipt")
    require(receipt["verifier_exit_code"] == receipt["build_exit_code"] == 0
            and receipt["final_source_integrity"] == "passed", "current proof verification did not pass")
    outcomes = receipt["checks"]
    positive = [gate for gate in outcomes if gate["status"] == "passed" and gate["exit_code"] == 0]
    expected_gap = [gate["name"] for gate in outcomes if
                    gate["status"] == "incomplete_expected_out_of_arxiv_scope" and gate["exit_code"] == 1]
    require(len(outcomes) == len({gate["name"] for gate in outcomes}) == 52 and
            len(positive) == receipt["positive_checks_passed"] == 51 and
            expected_gap == ["FinalPaperAcceptance"], "published gate outcomes differ from the declared scope")
    return "current receipt matches the proof commit, source inventories, gate results and manuscript files"


def _check_alignment(root, require_paired_receipt):
    root = Path(root).resolve()
    index = json.loads((root / "docs/paper-alignment.json").read_bytes(), object_pairs_hook=unique_keys)
    require(index["reference_sha256"] == BASE_HASH, "incorrect immutable baseline hashes")
    require(index["unresolved_symbol_references"] == [], "registry contains unresolved symbols")
    pair_hash = {p: sha((root / p).read_bytes()) for p in (TEX, PDF)}
    for ext, path in (("tex", TEX), ("pdf", PDF)):
        require(index["paired_manuscript"][ext + "_sha256"] == pair_hash[path], f"paired {ext.upper()} SHA-256 mismatch")
    tex = (root / TEX).read_text(encoding="utf-8")
    parsed = statements(tex)
    require(joined_hash(s.text for s in parsed) == BASE_STATEMENTS,
            "the 92 mathematical statements differ from the frozen baseline")
    base = local_baseline(root)
    historic = base[TEX].decode() if base is not None else None
    old = statements(historic) if historic is not None else None
    manifest = index["statements"]
    require(len(manifest) == len(parsed), "number of registry entries differs from manuscript")
    statuses = Counter()
    obligations = {"open": set(), "partial": set()}
    clause_ids = set()
    for i, (p, s) in enumerate(zip(parsed, manifest)):
        n = p.number
        require((s["number"], s["environment"], s["tex_label"]) == (n, p.kind, p.label),
                f"{n}: numbering, environment, or label differs from manuscript order")
        require(s["paired_tex_line"] == p.line, f"{n}: paired_tex_line must be {p.line}")
        require(s["statement_tex"] == p.text, f"{n}: statement text differs from the paired TeX")
        if old is not None:
            b = old[i]
            require((b.number, b.kind, b.label, b.text, b.line) == (n, p.kind, p.label, p.text, s["tex_line"]),
                    f"{n}: historical statement or baseline tex_line differs from frozen manuscript")
        expected = clauses(p)
        require(len(expected) == len(s["clauses"]), f"{n}: clause count differs from paper")
        for (key, part, text), c in zip(expected, s["clauses"]):
            require((key, part, text) == (c["clause"], c["part"], c["tex"]),
                    f"{key}: clause ID, part, or exact clause text differs from paired TeX")
            require(key not in clause_ids, f"{key}: duplicate registry clause")
            clause_ids.add(key)
            status = c["semantic_status"]
            statuses[status] += 1
            if status in obligations:
                obligations[status].add(key)
            for name in LINKS.get(key, ()):
                require(name in c["declared_names"], f"{key}: missing direct evidence {name}")
    require(joined_hash(f"{s['number']} {s['tex_line']}" for s in manifest) == BASE_LINES,
            "historical tex_line index differs from the frozen baseline")
    require(statuses == STATUS_COUNTS, f"status counts have changed: {dict(statuses)}")
    require(obligations == {"open": OPEN_CLAUSES, "partial": PARTIAL_CLAUSES},
            f"unexpected open/partial clauses: {obligations}")
    historical_names = check_historical_names(root, historic)
    changed = appendix_check(tex, manifest, parsed, historic)
    require(index["paired_manuscript"]["historical_appendix_rows"] == 73 and
            index["paired_manuscript"]["changed_relation_cells"] == len(changed),
            "paired metadata does not match the actual Appendix A comparison")
    mentions = check_docs(root, pair_hash, len(changed))
    refs = check_sources(root, index)
    receipt = check_receipts(root, pair_hash, index["paired_manuscript"], require_paired_receipt)
    return dict(numbered_environments=len(parsed), clauses=len(clause_ids), status_counts=dict(statuses),
                environments_with_open_or_partial=["1.2", "2.9", "4.5", "8.1", "8.2"], **refs,
                paired_receipt=receipt, paired_sha256=pair_hash, historical_appendix_rows=73, modified_relation_cells=len(changed),
                modified_relation_rows=changed, relation_count_mentions_checked=mentions,
                historical_constant_names=historical_names, direct_proof_rows=7, directly_cited_proof_declarations=8,
                baseline_check=("local Git blobs: both hashes, historical lines and complete tables"
                                if base is not None else
                                "pinned baseline digests, historical line-index fingerprint and registry hints; local historical blobs unavailable"),
                scope="Source text, hashes, declarations, and selected links. No Lean compilation or semantic proof check.")


def check_alignment(root: Path, *, require_paired_receipt=False) -> dict:
    """Return checked counts and provenance. A mismatch raises ValueError; files are read-only."""
    try:
        return _check_alignment(root, require_paired_receipt)
    except (KeyError, OSError, TypeError, IndexError) as error:
        raise Invalid("invalid or missing alignment input: " + str(error)) from error


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1], help="repository checkout")
    parser.add_argument("--require-paired-receipt", action="store_true",
                        help="also require the current 2026-12-04 receipt (release mode)")
    parser.add_argument("--json", action="store_true", help="emit a machine-readable report")
    args = parser.parse_args()
    try:
        report = check_alignment(args.root, require_paired_receipt=args.require_paired_receipt)
    except ValueError as error:
        print("paper alignment check failed: " + str(error), file=sys.stderr)
        sys.exit(1)
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print(f"Checked {report['numbered_environments']} environments, {report['clauses']} clauses, "
              f"{report['source_links']} source links; {report['modified_relation_cells']} changed Relation cells.")
        print(report["baseline_check"])
        print(report["paired_receipt"])
        print(report["scope"])
