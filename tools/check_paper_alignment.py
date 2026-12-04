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
# Baseline fingerprints for the 92 immutable mathematical statements and line index.
BASE_STATEMENTS = "8b23b3f3cfcf7e4ed7cfeaac2f848afcca36f81c56450aa899e5638dcde42892"
BASE_LINES = "0e87718473313a3b511b0efaab1043f4707c1625d0540c6852bda94b08c4adf5"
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
    for line in tex.split(r"\appendix\section{", 1)[1].split(r"\begin{thebibliography}", 1)[0].splitlines():
        if " & " not in line or r"\tabularnewline" not in line or r"\raggedright Statement &" in line:
            continue
        fields = line.split(" & ")
        require(len(fields) == 3 and fields[0].startswith(r"\raggedright ")
                and fields[2].startswith(r"\raggedright ") and fields[2].endswith(r"\tabularnewline"),
                f"unrecognized Appendix A row: {line[:110]}")
        result.append((fields[0].removeprefix(r"\raggedright ").strip(),
                       fields[1].removeprefix(r"\raggedright ").strip(),
                       fields[2].removeprefix(r"\raggedright ").removesuffix(r"\tabularnewline").strip()))
    require(len(result) == 92, f"Appendix A has {len(result)} data rows; expected 92")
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


def _strip_ns(name):
    for prefix in ("Paper.", "HolomorphicCoefficientDisks."):
        if name.startswith(prefix):
            return name[len(prefix):]
    return name


def appendix_check(tex, manifest, current):
    require("e5d5b1de" not in tex and "f78801ce" not in tex,
            "paired submission TeX must not retain superseded historical commit hashes")
    rows = appendix(tex)
    require(len(rows) == len(manifest) == 92, "Appendix A must have one row per numbered environment")
    all_decls = {n for s in manifest for c in s["clauses"] for n in c["declared_names"]}
    cited = set()
    appendix_decls = 0
    for (left, names_column, relation), entry in zip(rows, manifest):
        num = entry["number"]
        lbl = entry["tex_label"]
        expected_left = rf"\ref{{{lbl}}}" if lbl else num
        require(left == expected_left, f"Appendix A row {num}: left column {left!r} != {expected_left!r}")
        names = re.findall(r"\\path\{([^}]+)\}", names_column)
        require(names, f"Appendix A row {num}: no Lean declarations listed")
        stmt_decls = {n for c in entry["clauses"] for n in c["declared_names"]}
        bare_names = [_strip_ns(n) for n in names]
        for raw, bare in zip(names, bare_names):
            require(bare in stmt_decls,
                    f"Appendix A row {num}: declaration {raw!r} is not in registry statement {num}")
        appendix_decls += len(names)
        if relation.startswith("cited as the proof"):
            cited.add(num)
            expected_direct = DIRECT.get(num, [])
            require(bare_names[:len(expected_direct)] == expected_direct,
                    f"Appendix A row {num}: direct proof citations {expected_direct} must appear first, got {bare_names}")
    require(cited == set(DIRECT), f"Appendix A direct-proof rows differ: {cited ^ set(DIRECT)}")
    # Check every Lean identifier mentioned in the Formal verification subsection resolves to the registry.
    m_fv = re.search(r"\\subsection\*\{Formal verification\}(.*?)\\subsection\*\{Sketch of the proof\}", tex, re.S)
    require(m_fv is not None, "could not locate Formal verification subsection")
    for raw in re.findall(r"\\path\{([^}]+)\}", m_fv[1]):
        if "/" in raw or raw.endswith((".py", ".lean", ".json", ".md")) or raw in {"arxiv-submission_2026.12.03", "Paper.theorem_1_2"}:
            continue
        require(_strip_ns(raw) in all_decls, f"Formal verification cites unknown declaration {raw!r}")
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
        names = [v for v in named if re.fullmatch(r"[A-Za-z]\w*_\w+", v)]
        require(names == DIRECT.get(n, []), f"{n}: directly cited Lean theorems are {names}")
    return appendix_decls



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


def check_docs(root, pair_hash):
    scope_reports = ("docs/ARXIV_SCOPE.md", "docs/ARXIV_SCOPE.zh-CN.md")
    all_docs = (*scope_reports, "README.md", "README.zh-CN.md",
                "docs/FORMALIZATION_STATUS.md", "docs/FORMALIZATION_STATUS.zh-CN.md")
    for name in all_docs:
        path_obj = root / name
        doc = path_obj.read_text(encoding="utf-8")
        require(r"\operatorname" not in doc, f"{name}: contains MathJax-incompatible \\operatorname")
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
    return len(all_docs)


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
    appendix_decls = appendix_check(tex, manifest, parsed)
    require(index["paired_manuscript"]["appendix_rows"] == 92,
            "paired metadata must record 92 Appendix A rows")
    docs_checked = check_docs(root, pair_hash)
    refs = check_sources(root, index)
    receipt = check_receipts(root, pair_hash, index["paired_manuscript"], require_paired_receipt)
    return dict(numbered_environments=len(parsed), clauses=len(clause_ids), status_counts=dict(statuses),
                environments_with_open_or_partial=["1.2", "2.9", "4.5", "8.1", "8.2"], **refs,
                paired_receipt=receipt, paired_sha256=pair_hash, appendix_rows=92,
                appendix_listed_declarations=appendix_decls, docs_checked=docs_checked,
                historical_constant_names=historical_names, direct_proof_rows=7, directly_cited_proof_declarations=8,
                baseline_check=("local Git blobs: both hashes, 92 verbatim statements and baseline line index"
                                if base is not None else
                                "pinned baseline digests, 92 verbatim statements and baseline line-index fingerprint"),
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
              f"{report['source_links']} source links; {report['appendix_rows']} Appendix A rows "
              f"({report['appendix_listed_declarations']} listed declarations).")
        print(report["baseline_check"])
        print(report["paired_receipt"])
        print(report["scope"])
