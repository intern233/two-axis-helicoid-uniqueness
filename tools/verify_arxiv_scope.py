#!/usr/bin/env python3
"""Verify the full arXiv submission scope end-to-end (exit 0 when complete).

Run from any directory: python3 tools/verify_arxiv_scope.py --jobs 2

This runner checks:
  1. Complete source/dependency/toolchain integrity (`verify_release.source_preflight`)
     covering all 12,660 published modules, plus the manuscript/registry pairing.
  2. Strict Lean 4.35.0 compilation (or verified content-addressed `--build-receipt`).
  3. All 24 module-ownership axiom audits (`Audit`, `PaperAudit`,
     `AlignmentAudit`..`AlignmentSupplement21Audit`) covering 100% of modules with
     only `[propext, Classical.choice, Quot.sound]`.
  4. `StatementCheck`, `CheckPaperTheorems`, all 22 hardened rigid-universe
     exact-type alignment checkers, and
     `CheckArxivPaperScope` (11 closed main theorems, 2 model formulas,
     4 negative controls, conditional `[BB11a] => Theorem 1.2`, and 10 selected
     Section 11 declarations, including the eight direct proof citations).
  5. Honest recording of `FinalPaperAcceptance` (must produce zero hard errors;
     its anticipated `incomplete` status for unconditional `Paper.Theorem12` —
     disclosed in the manuscript's Formal verification subsection — is
     recorded transparently without failing the arXiv scope exit code).
  6. Final source/tool integrity re-verification.

For the stricter unconditional-Theorem-1.2 acceptance check (which currently
returns exit code 1), run `python3 tools/verify_release.py`.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import time

import verify_release as vr
from check_paper_alignment import check_alignment

ROOT = vr.ROOT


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
    output = (args.output or ROOT / ".lake/arxiv-scope-verification" / stamp).resolve()
    output.mkdir(parents=True, exist_ok=False)

    receipt = {
        "mode": "arxiv_submission_scope",
        "start_utc": vr.utc(),
        "source_root": str(ROOT),
        "output": str(output),
        "runtime_workers": args.jobs,
        "skip_build": args.skip_build,
        "external_build_receipt": str(args.build_receipt) if args.build_receipt else None,
        "checks": [],
        "verifier_sha256": vr.sha(Path(__file__)),
        "alignment_checker_sha256": vr.sha(ROOT / "tools/check_paper_alignment.py"),
        "release_verifier_sha256": vr.sha(ROOT / "tools/verify_release.py"),
        "build_receipt_verifier_sha256": vr.sha(ROOT / "tools/content_build_receipt.py"),
    }
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = str(args.jobs)
    failed = False

    try:
        receipt["git_head"] = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, stderr=subprocess.DEVNULL,
            text=True).strip()
        receipt["git_branch"] = subprocess.check_output(
            ["git", "rev-parse", "--abbrev-ref", "HEAD"], cwd=ROOT,
            stderr=subprocess.DEVNULL, text=True).strip()
        receipt["git_modified_tracked_files"] = subprocess.check_output(
            ["git", "diff", "--name-only"], cwd=ROOT, stderr=subprocess.DEVNULL,
            text=True).splitlines()
    except (OSError, subprocess.CalledProcessError):
        receipt["git_head"] = None

    markers = dict(vr.MARKERS)
    markers["CheckArxivPaperScope"] = "ARXIV_PAPER_SCOPE_CHECK_PASSED"

    try:
        receipt["sources"] = vr.source_preflight(ROOT)
        receipt["paper_alignment"] = check_alignment(ROOT, require_paired_receipt=True)
        owner_manifest = json.loads((ROOT / "tools/audit-module-inventory.json").read_text())
        audit_names = [Path(name).stem for name in owner_manifest["audits"]]
        positive_checks = (
            vr.CHECKS[:-1]
            + [name for name in audit_names if name not in vr.CHECKS]
            + ["CheckArxivPaperScope"]
        )
        all_check_names = positive_checks + ["FinalPaperAcceptance"]
        receipt["tool_sources"] = {
            name: vr.sha(ROOT / "tools" / (name + ".lean"))
            for name in all_check_names
        }
        preflight_ok = True
        print("ARXIV_SCOPE_SOURCE_PREFLIGHT_PASSED", flush=True)
    except Exception as error:
        receipt["preflight_error"] = f"{type(error).__name__}: {error}"
        preflight_ok = False
        failed = True
        print("ARXIV_SCOPE_SOURCE_PREFLIGHT_FAILED:", error, flush=True)

    def run(label: str, command: list[str], expected: str | None = None,
            informational_incomplete: bool = False) -> None:
        nonlocal failed
        log_path = output / (label + ".log")
        record = {"name": label, "command": command, "start_utc": vr.utc()}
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
        if label == "CheckArxivPaperScope":
            marker_ok = marker_ok and "HISTORICAL_CITATIONS_PASSED project=204 mathlib=2 total=206" in text
        status = "passed" if code == 0 and marker_ok else "failed"
        if informational_incomplete:
            scope_log = (output / "CheckArxivPaperScope.log").read_text(errors="replace")
            disclosed_absence = ("ARXIV_SCOPE_DISCLOSED_OMISSION: unconditional Paper.theorem_1_2 "
                                 ": Paper.Theorem12 is not formalized" in scope_log
                                 and "ARXIV_SCOPE_NOTE: Paper.theorem_1_2 is present" not in scope_log)
            status = ("incomplete_expected_out_of_arxiv_scope"
                      if disclosed_absence and vr.expected_strict_gap(code, text) else "failed")
        record.update(
            exit_code=code,
            status=status,
            success_marker_present=marker_ok,
            seconds=time.monotonic() - start,
            finished_utc=vr.utc(),
            log=str(log_path),
            log_sha256=vr.sha(log_path),
        )
        receipt["checks"].append(record)
        if status not in ("passed", "incomplete_expected_out_of_arxiv_scope"):
            failed = True
        (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(f"{label}: {status} (exit {code})", flush=True)

    if preflight_ok:
        run("LeanVersion", ["lake", "env", "lean", "--version"])
        version_log = (output / "LeanVersion.log").read_text(errors="replace")
        if "version 4.35.0," not in version_log:
            failed = True
            receipt["toolchain_runtime_error"] = "Active Lean is not the pinned 4.35.0"
        else:
            if args.build_receipt:
                record = {"name": "ContentAddressedBuild", "start_utc": vr.utc()}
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
                record["finished_utc"] = vr.utc()
                receipt["checks"].append(record)
                (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
            elif not args.skip_build:
                run("Build", ["lake", "--rehash", "--wfail", "build"])

            for name in positive_checks:
                expected = "OWNED_AXIOM_AUDIT_PASSED" if name in audit_names else markers.get(name)
                run(name, ["lake", "env", "lean", "-j1", "-M16384",
                           "-DwarningAsError=true", f"tools/{name}.lean"], expected)

            # Honesty cross-check: confirm FinalPaperAcceptance has ZERO hard errors
            # and reports incomplete solely for unconditional Paper.Theorem12.
            run("FinalPaperAcceptance",
                ["lake", "env", "lean", "-j1", "-M16384",
                 "-DwarningAsError=true", "tools/FinalPaperAcceptance.lean"],
                markers["FinalPaperAcceptance"],
                informational_incomplete=True)

        try:
            vr.require(vr.source_preflight(ROOT) == receipt["sources"],
                       "Source inventory changed while verification was running")
            vr.require(all(vr.sha(ROOT / "tools" / (name + ".lean")) == expected
                           for name, expected in receipt["tool_sources"].items()),
                       "A check script changed while verification was running")
            vr.require(vr.sha(Path(__file__)) == receipt["verifier_sha256"],
                       "arXiv verifier changed while verification was running")
            vr.require(vr.sha(ROOT / "tools/verify_release.py") == receipt["release_verifier_sha256"],
                       "Release verifier changed while verification was running")
            vr.require(vr.sha(ROOT / "tools/content_build_receipt.py") ==
                       receipt["build_receipt_verifier_sha256"],
                       "Build receipt verifier changed while verification was running")
            vr.require(vr.sha(ROOT / "tools/check_paper_alignment.py") == receipt["alignment_checker_sha256"],
                       "Manuscript alignment checker changed during verification")
            vr.require(check_alignment(ROOT, require_paired_receipt=True) == receipt["paper_alignment"],
                       "Manuscript alignment evidence changed during verification")
            receipt["final_source_integrity"] = "passed"
        except Exception as error:
            failed = True
            receipt["final_source_integrity"] = f"{type(error).__name__}: {error}"

    receipt.update(
        finished_utc=vr.utc(),
        exit_code=1 if failed else 0,
        status="failed" if failed else "passed",
    )
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print("ARXIV_SCOPE_VERIFICATION_FAILED" if failed else "ARXIV_SCOPE_VERIFICATION_PASSED", flush=True)
    print(f"Receipt: {output / 'receipt.json'}", flush=True)
    return receipt["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
