#!/usr/bin/env python3
"""Verify the release sources, build, and run every statement/axiom gate.

Run from any directory: python3 tools/verify_release.py --jobs 2
The final-paper gate currently reports incomplete when a closed Theorem 1.2
is absent. Other checks still run, and any failure makes this command fail.
No theorem statement is weakened to make the completion gate pass.

--jobs sets Lean/Lake runtime workers through LEAN_NUM_THREADS; it is not a
promise that Lake creates at most that many external compiler processes.
The independent audit commands always run sequentially. For strict process
slot limits, perform a controlled build first, then use --skip-build.
"""
from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN = "leanprover/lean4:v4.35.0"
MATHLIB_REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
CHECKS = ["StatementCheck", "Audit", "CheckPaperTheorems", "PaperAudit",
          "CheckFinalAlignment", "CheckFaithfulAlignment", "CheckSection8Alignment",
          "CheckSection8IntegerSpin", "CheckSection8GeneralSurface",
          "CheckConstruction29AndBlowdown",
          "CheckTrackACM4AndSmoothSpin", "CheckTrackA2SlabExterior",
          "CheckTrackA2ConicalQuadratic", "CheckTrackA2CoverAndHalfTurn",
          "CheckTrackA2DisjointDoubleLeaf", "CheckTrackA2AffineHalfspaceBarrier",
          "CheckTrackA2AffineFlatBarrier", "CheckTrackA2HarmonicAndIsolated",
          "CheckTrackA2IsolatedOriginNonflat", "CheckTrackBTwistingConeAndB1",
          "CheckTrackBTwoGraphReduction", "CheckTrackBVerticalProfileDichotomy",
          "CheckUniversalCoverAndPerronUniformization",
          "CheckUnconditionalDoubleLeafPlanarity",
          "CheckBranch2HalfspaceRigidity",
          "CheckSection8AllGenusMulticurveSpin",
          "FinalPaperAcceptance"]
MARKERS = {
    "StatementCheck": "STATEMENT_CHECK_PASSED",
    "Audit": "OWNED_AXIOM_AUDIT_PASSED",
    "CheckPaperTheorems": "PAPER_PROGRESS_CHECK_PASSED",
    "PaperAudit": "OWNED_AXIOM_AUDIT_PASSED",
    "CheckFinalAlignment": "FINAL_ALIGNMENT_TYPES_CHECKED",
    "CheckFaithfulAlignment": "FAITHFUL_ALIGNMENT_TYPES_CHECKED",
    "CheckSection8Alignment": "SECTION8_ALIGNMENT_TYPES_CHECKED",
    "CheckSection8IntegerSpin": "SECTION8_INT_SPIN_TYPES_CHECKED",
    "CheckSection8GeneralSurface": "SECTION8_GENERAL_SURFACE_TYPES_CHECKED",
    "CheckConstruction29AndBlowdown": "CONSTRUCTION29_BLOWDOWN_TYPES_CHECKED",
    "CheckTrackACM4AndSmoothSpin": "TRACK_A_CM4_SPIN_TYPES_CHECKED",
    "CheckTrackA2SlabExterior": "TRACK_A2_SLAB_EXTERIOR_TYPES_CHECKED",
    "CheckTrackA2ConicalQuadratic": "TRACK_A2_CONICAL_QUADRATIC_TYPES_CHECKED",
    "CheckTrackA2CoverAndHalfTurn": "TRACK_A2_COVER_HALFTURN_TYPES_CHECKED",
    "CheckTrackA2DisjointDoubleLeaf": "TRACK_A2_DISJOINT_DOUBLE_LEAF_TYPES_CHECKED",
    "CheckTrackA2AffineHalfspaceBarrier": "TRACK_A2_AFFINE_HALFSPACE_TYPES_CHECKED",
    "CheckTrackA2AffineFlatBarrier": "TRACK_A2_AFFINE_FLAT_TYPES_CHECKED",
    "CheckTrackA2HarmonicAndIsolated": "TRACK_A2_HARMONIC_ISOLATED_TYPES_CHECKED",
    "CheckTrackA2IsolatedOriginNonflat": "TRACK_A2_ISOLATED_NONFLAT_TYPES_CHECKED",
    "CheckTrackBTwistingConeAndB1": "TRACK_B_TWISTING_B1_TYPES_CHECKED",
    "CheckTrackBTwoGraphReduction": "TRACK_B_TWO_GRAPH_TYPES_CHECKED",
    "CheckTrackBVerticalProfileDichotomy": "TRACK_B_VERTICAL_PROFILE_TYPES_CHECKED",
    "CheckUniversalCoverAndPerronUniformization": "UNIVERSAL_COVER_PERRON_TYPES_CHECKED",
    "CheckUnconditionalDoubleLeafPlanarity": "UNCONDITIONAL_DOUBLE_LEAF_PLANARITY_TYPES_CHECKED",
    "CheckBranch2HalfspaceRigidity": "BRANCH2_HALFSPACE_RIGIDITY_TYPES_CHECKED",
    "CheckSection8AllGenusMulticurveSpin": "SECTION8_ALL_GENUS_MULTICURVE_SPIN_TYPES_CHECKED",
    "FinalPaperAcceptance": "FINAL_PAPER_ACCEPTANCE_PASSED",
}
_PAPER_NAMESPACE = "TwoAxisHelicoid.Paper."
_STRICT_PROOFS = {
    _PAPER_NAMESPACE + "corollary_1_3": _PAPER_NAMESPACE + "Corollary13",
    _PAPER_NAMESPACE + "corollary_1_3_axis_reading": _PAPER_NAMESPACE + "Corollary13AxisReading",
    _PAPER_NAMESPACE + "corollary_1_3_hw08": _PAPER_NAMESPACE + "Corollary13HW08",
    _PAPER_NAMESPACE + "hw08_class_nonempty": _PAPER_NAMESPACE + "HW08ClassNonempty",
    _PAPER_NAMESPACE + "remark_whw_scope": _PAPER_NAMESPACE + "RemarkWHWScope",
    _PAPER_NAMESPACE + "theorem_1_5_part_1": _PAPER_NAMESPACE + "Theorem15Part1",
    _PAPER_NAMESPACE + "theorem_1_5_part_2": _PAPER_NAMESPACE + "Theorem15Part2",
    _PAPER_NAMESPACE + "theorem_1_5_part_2_sphere": _PAPER_NAMESPACE + "Theorem15Part2Sphere",
    _PAPER_NAMESPACE + "theorem_1_5_part_3": _PAPER_NAMESPACE + "Theorem15Part3",
    "TwoAxisHelicoid.original_annals_theorem_one_one": "TwoAxisHelicoid.OriginalPositionalTheoremOneOne",
    "TwoAxisHelicoid.placed_original_annals_theorem_one_one": "TwoAxisHelicoid.PlacedPositionalJointTheoremOneOne",
}
_STRICT_CONTROLS = (
    "theorem_1_2_of_bernstein_breiner", "theorem_1_2_of_two_lines_asymptotic",
    "theorem_1_2_given_asymptotic_helicoids", "theorem_1_2_of_two_axis_parts_2_3",
)
_STRICT_MODELS = ("paper_model_holomorphic_differential", "paper_model_integral_formula")
_STRICT_MISSING = "FINAL_PAPER_INCOMPLETE: no closed theorem " + _PAPER_NAMESPACE + "theorem_1_2 : " + _PAPER_NAMESPACE + "Theorem12"
_STRICT_SUMMARY = "FINAL_PAPER_ACCEPTANCE_FAILED: a required closed theorem is missing or invalid"


def expected_strict_gap(exit_code: int, text: str) -> bool:
    """True only for the complete 11/4/2 transcript with exactly the two allowed errors."""
    if exit_code != 1:
        return False
    # Lean wraps its axiom array; consume only a closed list of allowed axiom identifiers.
    # Other whitespace or whole diagnostic blocks must never disappear in normalization.
    allowed = r"(?:propext|Classical\.choice|Quot\.sound)"
    closed = re.compile(r"^FINAL_PAPER_CLOSED_TYPE_CHECKED: (\S+) : (\S+); axioms = "
                        r"\[\s*(" + allowed + r"(?:,\s*" + allowed + r")*)?\s*\]$", re.M)
    seen = Counter()

    def consume_closed(match):
        proof, goal, axioms = match.groups()
        if _STRICT_PROOFS.get(proof) != goal:
            return match[0]
        names = [s.strip() for s in axioms.split(",")] if axioms else []
        if len(names) != len(set(names)):
            return match[0]
        seen[proof] += 1
        return ""

    rest = closed.sub(consume_closed, text.replace("\r\n", "\n"))
    if seen != Counter(_STRICT_PROOFS.keys()):
        return False
    remaining = Counter()
    for line in rest.splitlines():
        if not line.strip():
            continue
        # Accept either relative or absolute invocation of this exact file.
        line = re.sub(r"^(?:[^\n]*/)?tools/FinalPaperAcceptance\.lean:\d+:\d+: error: ",
                      "strict error: ", line)
        remaining[line] += 1
    expected = ["strict error: " + _STRICT_MISSING, "strict error: " + _STRICT_SUMMARY]
    expected.extend("FINAL_PAPER_NEGATIVE_CONTROL_PASSED: " + _PAPER_NAMESPACE + c + " is not closed Theorem 1.2"
                    for c in _STRICT_CONTROLS)
    expected.extend("MODEL_FORMULA_CHECKED: " + _PAPER_NAMESPACE + m + "; exact explicit statement and axioms"
                    for m in _STRICT_MODELS)
    return remaining == Counter(expected)


def utc() -> str:
    return datetime.now(timezone.utc).isoformat()


def sha(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def header_imports(path: Path) -> list[str]:
    """Read only Lean's header, ignoring nested comments and line comments."""
    imports: list[str] = []
    depth = 0
    with path.open(encoding="utf-8") as stream:
        for raw in stream:
            i = 0
            visible: list[str] = []
            while i < len(raw):
                if raw.startswith("/-", i):
                    depth += 1
                    i += 2
                elif depth and raw.startswith("-/", i):
                    depth -= 1
                    i += 2
                elif depth:
                    i += 1
                elif raw.startswith("--", i):
                    break
                else:
                    visible.append(raw[i])
                    i += 1
            line = "".join(visible).strip()
            if not line or line in {"prelude", "module"}:
                continue
            match = re.fullmatch(r"(?:public\s+)?import\s+(?:all\s+)?(.+)", line)
            if not match:
                break
            imports.extend(match.group(1).split())
    return imports


def source_preflight(root: Path = ROOT) -> dict:
    inventory_path = root / "source_inventory.json"
    inventory = json.loads(inventory_path.read_text())
    sources = inventory["source_files"]
    actual = {p.relative_to(root).as_posix()
              for p in (root / "TwoAxisHelicoid").rglob("*.lean")}
    actual.update(p.name for p in root.glob("*.lean"))
    require(actual == set(sources), "Inventory and actual project source files differ")
    graph: dict[str, list[str]] = {}
    total_bytes = 0
    for relative, expected in sources.items():
        path = root / relative
        require(path.resolve().is_relative_to(root.resolve()), "Source path escapes repository")
        require(path.stat().st_size == expected["bytes"], f"Source size mismatch: {relative}")
        require(sha(path) == expected["sha256"], f"Source hash mismatch: {relative}")
        module = relative.removesuffix(".lean").replace("/", ".")
        require(module == expected["module"], f"Module/path mismatch: {relative}")
        require(module not in graph, f"Duplicate module: {module}")
        imports = [name for name in header_imports(path)
                   if name.startswith("TwoAxisHelicoid.") or name == "TwoAxisHelicoid" or name in
                   set(inventory.get("entrypoints", [inventory["entrypoint"]]))]
        require(set(imports) == set(expected["project_imports"]),
                f"Direct project import mismatch: {relative}")
        graph[module] = list(dict.fromkeys(imports))
        total_bytes += expected["bytes"]
    require(len(graph) == inventory["module_count"], "Inventory module count mismatch")
    require(total_bytes == inventory["total_source_bytes"], "Inventory total bytes mismatch")
    require(all(dep in graph for deps in graph.values() for dep in deps),
            "Project dependency missing from inventory")
    covered = set()
    frontier = list(inventory.get("entrypoints", [inventory["entrypoint"]]))
    while frontier:
        module = frontier.pop()
        require(module in graph, f"Unknown entrypoint/import: {module}")
        if module in covered:
            continue
        covered.add(module)
        frontier.extend(graph[module])
    require(covered == set(graph), "Entrypoint closure does not cover all inventoried sources")
    owners = json.loads((root / "tools/audit-module-inventory.json").read_text())
    require(owners["source_inventory_sha256"] == sha(inventory_path), "Stale audit inventory")
    audited = set()
    for filename, audit in owners["audits"].items():
        require(Path(filename).name == filename and filename.endswith(".lean"),
                "Invalid audit script name")
        require(sha(root / "tools" / filename) == audit["audit_sha256"],
                f"Audit source hash mismatch: {filename}")
        closure = set()
        todo = [audit["root"]]
        while todo:
            module = todo.pop()
            if module in closure:
                continue
            require(module in graph, f"Unknown audit module: {module}")
            closure.add(module)
            todo.extend(graph[module])
        require(closure == set(audit["modules"]), f"Audit closure mismatch: {filename}")
        require(len(closure) == audit["module_count"], f"Audit module count mismatch: {filename}")
        audited.update(closure)
    require(audited == set(graph), "Some project modules have no ownership audit")
    require((root / "lean-toolchain").read_text().strip() == TOOLCHAIN,
            "Unexpected Lean toolchain")
    manifest = json.loads((root / "lake-manifest.json").read_text())
    mathlib = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    require(len(mathlib) == 1 and mathlib[0]["rev"] == MATHLIB_REV,
            "Unexpected mathlib revision")
    return {"module_count": len(graph), "source_bytes": total_bytes,
            "inventory_sha256": sha(inventory_path),
            "audit_inventory_sha256": sha(root / "tools/audit-module-inventory.json"),
            "lakefile_toml_sha256": sha(root / "lakefile.toml"),
            "lake_manifest_sha256": sha(root / "lake-manifest.json"),
            "toolchain": TOOLCHAIN, "mathlib_revision": MATHLIB_REV}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=2,
                        help="Lean/Lake runtime workers (default: 2); audits remain sequential")
    build_mode = parser.add_mutually_exclusive_group()
    build_mode.add_argument("--skip-build", action="store_true",
                            help="Audit previously built artifacts; receipt does not claim a new build")
    build_mode.add_argument("--build-receipt", type=Path,
                            help="Verify every source/dependency/artifact digest of a complete direct Lean build of this exact Git checkout")
    parser.add_argument("--output", type=Path, help="New receipt directory (must not exist)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    output = args.output or ROOT / ".lake/release-verification" / stamp
    output = output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    receipt = {"start_utc": utc(), "source_root": str(ROOT), "output": str(output),
               "runtime_workers": args.jobs, "skip_build": args.skip_build,
               "external_build_receipt": str(args.build_receipt) if args.build_receipt else None,
               "checks": [], "verifier_sha256": sha(Path(__file__)),
               "build_receipt_verifier_sha256": sha(ROOT / "tools/content_build_receipt.py")}
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = str(args.jobs)
    failed = False
    try:
        receipt["git_head"] = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, stderr=subprocess.DEVNULL,
            text=True).strip()
        receipt["git_modified_tracked_files"] = subprocess.check_output(
            ["git", "diff", "--name-only"], cwd=ROOT, stderr=subprocess.DEVNULL,
            text=True).splitlines()
    except (OSError, subprocess.CalledProcessError):
        receipt["git_head"] = None  # Source archives need not contain .git.
    try:
        receipt["sources"] = source_preflight()
        owner_manifest = json.loads((ROOT / "tools/audit-module-inventory.json").read_text())
        audit_names = [Path(name).stem for name in owner_manifest["audits"]]
        check_names = CHECKS[:-1] + [name for name in audit_names if name not in CHECKS] + CHECKS[-1:]
        receipt["tool_sources"] = {name: sha(ROOT / "tools" / (name + ".lean"))
                                   for name in check_names}
        preflight_ok = True
        print("RELEASE_SOURCE_PREFLIGHT_PASSED", flush=True)
    except Exception as error:
        receipt["preflight_error"] = f"{type(error).__name__}: {error}"
        preflight_ok = False
        failed = True
        print("RELEASE_SOURCE_PREFLIGHT_FAILED:", error, flush=True)

    def run(label: str, command: list[str], expected: str | None = None) -> None:
        nonlocal failed
        log_path = output / (label + ".log")
        record = {"name": label, "command": command, "start_utc": utc()}
        start = time.monotonic()
        try:
            with log_path.open("w") as log:
                result = subprocess.run(command, cwd=ROOT, env=env, stdout=log,
                                        stderr=subprocess.STDOUT)
            code = result.returncode
        except OSError as error:
            log_path.write_text(f"{type(error).__name__}: {error}\n")
            code = 127
        text = log_path.read_text(errors="replace")
        marker_ok = expected is None or expected in text
        status = "passed" if code == 0 and marker_ok else "failed"
        if label == "FinalPaperAcceptance" and expected_strict_gap(code, text):
            status = "incomplete"
        record.update(exit_code=code, status=status, success_marker_present=marker_ok,
                      seconds=time.monotonic() - start, finished_utc=utc(),
                      log=str(log_path), log_sha256=sha(log_path))
        receipt["checks"].append(record)
        if status != "passed":
            failed = True
        (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(f"{label}: {status} (exit {code})", flush=True)

    # Source integrity is an admission requirement; never build a mismatched tree.
    # A theorem gate's anticipated failure is not a reason to skip other audits.
    if preflight_ok:
        run("LeanVersion", ["lake", "env", "lean", "--version"])
        version_log = (output / "LeanVersion.log").read_text(errors="replace")
        if "version 4.35.0," not in version_log:
            failed = True
            receipt["toolchain_runtime_error"] = "Active Lean is not the pinned 4.35.0"
        else:
            if args.build_receipt:
                record = {"name": "ContentAddressedBuild", "start_utc": utc()}
                try:
                    from content_build_receipt import validate_build_receipt
                    prefix = subprocess.check_output(
                        ["lake", "env", "lean", "--print-prefix"], cwd=ROOT,
                        env=env, text=True).strip()
                    record["verification"] = validate_build_receipt(
                        ROOT, args.build_receipt, Path(prefix) / "bin/lean")
                    record.update(status="passed", exit_code=0)
                    print("CONTENT_ADDRESSED_BUILD_VERIFIED", flush=True)
                except Exception as error:
                    record.update(status="failed", exit_code=1,
                                  error=f"{type(error).__name__}: {error}")
                    failed = True
                    print("CONTENT_ADDRESSED_BUILD_FAILED:", error, flush=True)
                record["finished_utc"] = utc()
                receipt["checks"].append(record)
                (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
            elif not args.skip_build:
                run("Build", ["lake", "--rehash", "--wfail", "build"])
            for name in check_names:
                expected = "OWNED_AXIOM_AUDIT_PASSED" if name in audit_names else MARKERS.get(name)
                run(name, ["lake", "env", "lean", "-j1", "-M16384",
                           "-DwarningAsError=true", f"tools/{name}.lean"], expected)
        try:
            require(source_preflight() == receipt["sources"],
                    "Source inventory changed while verification was running")
            require(all(sha(ROOT / "tools" / (name + ".lean")) == expected
                        for name, expected in receipt["tool_sources"].items()),
                    "A check script changed while verification was running")
            require(sha(Path(__file__)) == receipt["verifier_sha256"],
                    "Verifier changed while verification was running")
            require(sha(ROOT / "tools/content_build_receipt.py") ==
                    receipt["build_receipt_verifier_sha256"],
                    "Build receipt verifier changed while verification was running")
            receipt["final_source_integrity"] = "passed"
        except Exception as error:
            failed = True
            receipt["final_source_integrity"] = f"{type(error).__name__}: {error}"
    receipt.update(finished_utc=utc(), exit_code=1 if failed else 0,
                   status="incomplete_or_failed" if failed else "passed")
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print("RELEASE_VERIFICATION_FAILED" if failed else "RELEASE_VERIFICATION_PASSED", flush=True)
    print(f"Receipt: {output / 'receipt.json'}", flush=True)
    return receipt["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
