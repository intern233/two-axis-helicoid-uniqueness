#!/usr/bin/env python3
"""Negative controls for the receipt verifier; no Lean compilation is performed.

The tiny synthetic artifacts test integrity checks only. They are never
presented as Lean proofs or used in a release build.
"""
import json
from pathlib import Path
import tempfile
from content_build_receipt import FLAGS, MATHLIB_REV, TOOLCHAIN, digest, sha, validate_build_receipt


def main() -> None:
    with tempfile.TemporaryDirectory(prefix="receipt-integrity-controls-") as temp:
        root = Path(temp) / "source"
        root.mkdir()
        out = root / ".lake/build/lib/lean"
        out.mkdir(parents=True)
        run = Path(temp) / "run"
        run.mkdir()
        lean = Path(temp) / "synthetic-compiler"
        lean.write_bytes(b"Synthetic verifier fixture, not a Lean executable\n")
        (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
        (root / "lake-manifest.json").write_text("{}\n")
        sources = {}
        for name, dependencies in (("A", []), ("B", ["A"])):
            path = root / (name + ".lean")
            path.write_text("-- Synthetic source integrity fixture: " + name + "\n")
            sources[path.name] = {"module": name, "bytes": path.stat().st_size,
                                  "sha256": sha(path), "project_imports": dependencies}
        (root / "source_inventory.json").write_text(json.dumps({"source_files": sources}))
        head, tree = "1" * 40, "2" * 40
        config = {"git_head": head, "source_tree": tree, "source_root": str(root),
                  "output_root": str(out), "flags": FLAGS, "module_count": 2,
                  "mathlib_revision": MATHLIB_REV, "mathlib_modified_tracked_files": [],
                  "lean_binary_sha256": sha(lean), "lean_version": "Lean (version 4.35.0, fixture)",
                  "inventory_sha256": sha(root / "source_inventory.json"),
                  "lake_manifest_sha256": sha(root / "lake-manifest.json")}
        (run / "configuration.json").write_text(json.dumps(config))
        result = {"status": "finished", "exit_code": 0, "git_head": head,
                  "failed": 0, "blocked": 0, "completed": 2, "module_count": 2,
                  "failed_modules": [], "blocked_modules": [], "unfinished_modules": []}
        result_file = run / "result.json"
        result_file.write_text(json.dumps(result))
        signature = digest({key: config[key] for key in
            ("flags", "lean_binary_sha256", "mathlib_revision", "lake_manifest_sha256")})
        records = {}
        for relative, source in sources.items():
            name = source["module"]
            artifact = out / (name + ".olean")
            artifact.write_bytes(("SYNTHETIC NON-LEAN ARTIFACT " + name).encode())
            log = run / (name + ".log")
            log.write_text("Synthetic fixture, no compiler was invoked.\n")
            artifacts = {artifact.name: {"bytes": artifact.stat().st_size, "sha256": sha(artifact)}}
            dependencies = {dep: records[dep]["artifact_key"] for dep in source["project_imports"]}
            records[name] = {"module": name, "exit_code": 0, "mode": "built",
                "source_sha256": source["sha256"], "log": str(log), "artifacts": artifacts,
                "artifact_key": digest(artifacts),
                "input_key": digest({"toolchain": signature, "source": source["sha256"],
                                     "dependencies": dependencies})}
        events = run / "module-results.jsonl"
        def save() -> None:
            events.write_text("".join(json.dumps(record) + "\n" for record in records.values()))
        def check() -> dict:
            return validate_build_receipt(root, result_file, lean, git_head=head, git_tree=tree)
        def rejected(label: str, expected: str) -> None:
            try:
                check()
            except ValueError as error:
                assert expected in str(error), (label, str(error))
            else:
                raise AssertionError(label + " mutation was accepted")
            controls.append(label)
        save()
        assert check()["module_count"] == 2
        controls = []
        source = root / "A.lean"
        original_source = source.read_bytes()
        source.write_bytes(original_source + b"changed")
        rejected("source", "Source content changed")
        source.write_bytes(original_source)
        artifact = out / "A.olean"
        original_artifact = artifact.read_bytes()
        artifact.write_bytes(original_artifact + b"changed")
        rejected("artifact", "Compiled artifact content changed")
        # Updating A's artifact record still cannot validate stale dependent B.
        original_record = json.loads(json.dumps(records["A"]))
        records["A"]["artifacts"]["A.olean"] = {
            "bytes": artifact.stat().st_size, "sha256": sha(artifact)}
        records["A"]["artifact_key"] = digest(records["A"]["artifacts"])
        save()
        rejected("dependency", "dependency/toolchain input digest differs")
        records["A"] = original_record
        artifact.write_bytes(original_artifact)
        save()
        assert check()["status"] == "passed"
        print(json.dumps({"fixture_only": True, "lean_compilation_performed": False,
                          "rejected_mutations": controls, "status": "passed"}))


if __name__ == "__main__":
    main()
