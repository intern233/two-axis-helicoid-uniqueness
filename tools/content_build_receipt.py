#!/usr/bin/env python3
"""Verify a complete, content-addressed direct Lean build of this exact checkout.

This verifies build provenance and every project artifact. The kernel axiom and
exact theorem audits are separate mandatory checks in verify_release.py.
A receipt from an earlier Git revision cannot stand in for the current revision.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import subprocess

TOOLCHAIN = "leanprover/lean4:v4.35.0"
MATHLIB_REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
FLAGS = ["-j1", "-M16384", "-DwarningAsError=true"]


def sha(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(2**20), b""):
            h.update(block)
    return h.hexdigest()


def digest(value: object) -> str:
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def validate_build_receipt(root: Path, result_file: Path, lean_binary: Path,
                           *, git_head: str | None = None,
                           git_tree: str | None = None) -> dict:
    root, result_file = root.resolve(), result_file.resolve()
    directory = result_file.parent
    result = json.loads(result_file.read_text())
    config_file = directory / "configuration.json"
    config = json.loads(config_file.read_text())
    require(result.get("status") == "finished" and result.get("exit_code") == 0,
            "Build did not finish successfully")
    require(all(result.get(key) == 0 for key in ("failed", "blocked")),
            "Build reports failed or blocked modules")
    require(all(result.get(key) == [] for key in
                ("failed_modules", "blocked_modules", "unfinished_modules")),
            "Build has failed, blocked, or unfinished modules")
    if git_head is None:
        git_head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root,
                                           text=True).strip()
        git_tree = subprocess.check_output(["git", "rev-parse", "HEAD^{tree}"], cwd=root,
                                           text=True).strip()
        require(not subprocess.check_output(
            ["git", "status", "--porcelain=v1", "--untracked-files=no"], cwd=root,
            text=True).strip(), "Checkout has tracked modifications")
    require(result.get("git_head") == config.get("git_head") == git_head,
            "Build Git revision differs from the checkout")
    require(config.get("source_tree") == git_tree, "Build Git tree differs from the checkout")
    require(Path(config["source_root"]).resolve() == root,
            "Build belongs to a different checkout directory")
    require((root / "lean-toolchain").read_text().strip() == TOOLCHAIN,
            "Unexpected source toolchain")
    require(config.get("flags") == FLAGS, "Build compiler flags differ from the strict flags")
    require(config.get("mathlib_revision") == MATHLIB_REV and
            config.get("mathlib_modified_tracked_files") == [],
            "Build mathlib revision or tracked state differs")
    require(config.get("lean_binary_sha256") == sha(lean_binary),
            "Build Lean executable differs from the active executable")
    require("version 4.35.0," in config.get("lean_version", ""),
            "Build used an unexpected Lean version")
    require(config.get("inventory_sha256") == sha(root / "source_inventory.json"),
            "Build source inventory differs from the checkout")
    require(config.get("lake_manifest_sha256") == sha(root / "lake-manifest.json"),
            "Build dependency manifest differs from the checkout")
    inventory = json.loads((root / "source_inventory.json").read_text())["source_files"]
    modules = {entry["module"]: (relative, entry) for relative, entry in inventory.items()}
    require(len(modules) == len(inventory), "Source inventory has duplicate module names")
    require(result.get("completed") == result.get("module_count") ==
            config.get("module_count") == len(modules), "Build module coverage differs")
    output = Path(config["output_root"]).resolve()
    require((root / ".lake/build/lib/lean").resolve() == output,
            "Audits would import a different project artifact directory")
    events_file = directory / "module-results.jsonl"
    events = [json.loads(line) for line in events_file.read_text().splitlines() if line]
    records = {entry["module"]: entry for entry in events}
    require(len(records) == len(events) and set(records) == set(modules),
            "Per-module build records do not cover every source exactly once")
    signature = digest({key: config[key] for key in
        ("flags", "lean_binary_sha256", "mathlib_revision", "lake_manifest_sha256")})
    artifact_count, artifact_bytes = 0, 0
    for module, (relative, source) in modules.items():
        record = records[module]
        require(record.get("exit_code") == 0 and record.get("mode") in ("built", "reused"),
                f"Module did not pass: {module}")
        path = root / relative
        require(path.stat().st_size == source["bytes"] and sha(path) == source["sha256"],
                f"Source content changed: {module}")
        require(record.get("source_sha256") == source["sha256"],
                f"Module source digest differs: {module}")
        dependencies = {dependency: records[dependency]["artifact_key"]
                        for dependency in dict.fromkeys(source["project_imports"])}
        expected = digest({"toolchain": signature, "source": source["sha256"],
                           "dependencies": dependencies})
        require(record.get("input_key") == expected,
                f"Module dependency/toolchain input digest differs: {module}")
        artifacts = record.get("artifacts", {})
        required = module.replace(".", "/") + ".olean"
        require(required in artifacts, f"Main compiled artifact missing: {module}")
        actual = {}
        main = output / required
        for artifact in (main, Path(str(main) + ".private"),
                         Path(str(main) + ".server"), main.with_suffix(".ilean")):
            if artifact.is_file():
                actual[str(artifact.relative_to(output))] = {
                    "sha256": sha(artifact), "bytes": artifact.stat().st_size}
        require(actual == artifacts, f"Compiled artifact content changed: {module}")
        require(record.get("artifact_key") == digest(actual),
                f"Compiled artifact aggregate digest differs: {module}")
        require(Path(record.get("log", "")).is_file(),
                f"Original compiler log is absent: {module}")
        artifact_count += len(actual)
        artifact_bytes += sum(entry["bytes"] for entry in actual.values())
    return {"status": "passed", "git_head": git_head, "git_tree": git_tree,
            "module_count": len(modules), "artifact_count": artifact_count,
            "artifact_bytes": artifact_bytes,
            "build_result": str(result_file), "build_result_sha256": sha(result_file),
            "build_configuration_sha256": sha(config_file),
            "module_records_sha256": sha(events_file),
            "source_inventory_sha256": config["inventory_sha256"],
            "lean_binary_sha256": config["lean_binary_sha256"],
            "build_mode": "all-source-content-addressed-build",
            "kernel_audits_required_separately": True}
