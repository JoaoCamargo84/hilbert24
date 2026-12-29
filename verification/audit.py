"""Check the reviewed statements and optionally export them for Lake Comparator."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
# Lean 4.36.0, Lake/CLI/Check.lean, compareIt. Include every kernel primitive
# even when the selected theorem proofs happen not to reference it.
BUILTINS = ("Quot", "Quot.mk", "Quot.lift", "Quot.ind")
PRIMITIVES = (
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft",
    "Nat.shiftRight", "String.ofList", "Char.ofNat", "List", "eagerReduce",
    "Nat", "String", "String.mk", "Char", "optParam", "autoParam",
    "semiOutParam", "outParam",
)
REPORT = re.compile(
    r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    re.MULTILINE,
)


def targets(config):
    names = config["theorem_names"]
    if not names or len(names) != len(set(names)):
        raise ValueError("Expected a nonempty list of distinct theorems")
    if any(not re.fullmatch(r"PWS(?:\.[\w']+)+", name) for name in names):
        raise ValueError("Expected qualified PWS theorem names")
    if set(config["permitted_axioms"]) != STANDARD or config.get("definition_names"):
        raise ValueError("Expected the standard axiom list and no definition holes")
    if (config["challenge_module"], config["solution_module"]) != (
        "Challenge", "Logics.Classical.Propositional"
    ):
        raise ValueError("Unexpected challenge or solution module")
    return names


def check_reports(names, text):
    reports = REPORT.findall(text)
    if [name for name, _ in reports] != names:
        raise ValueError("Missing, duplicate or unexpected Lean axiom report")
    for name, axioms in reports:
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - STANDARD
        if extra:
            raise ValueError(f"{name} uses forbidden axioms {sorted(extra)}")


def export_reference(names, dest):
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as work:
        tmp = Path(work) / "reference.ndjson"
        with tmp.open("wb") as stream:
            roots = [*BUILTINS, *names, *sorted(STANDARD), *PRIMITIVES]
            subprocess.run(["lake", "env", "leanexport", "Challenge", "--", *roots],
                           cwd=ROOT, stdout=stream, check=True)
        digest = hashlib.sha256()
        with tmp.open("rb") as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
        if not tmp.stat().st_size:
            raise ValueError("Empty reference export")
        # Publish only a complete export. Refuse to overwrite an earlier reference.
        if dest.exists():
            raise FileExistsError(dest)
        tmp.rename(dest)
    print(f"{digest.hexdigest()}  {dest}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="new file for a trusted reference export")
    args = parser.parse_args()
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    names = targets(config)
    if args.export and args.export.exists():
        parser.error("Choose a fresh reference path")
    subprocess.run(["lake", "build", "Challenge"], cwd=ROOT, check=True)
    code = "import Challenge\n" + "".join(f"#print axioms {name}\n" for name in names)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                            input=code, encoding="utf-8", stdout=subprocess.PIPE)
    print(result.stdout, end="")
    result.check_returncode()
    check_reports(names, result.stdout)
    print(f"Checked {len(names)} reference declarations and their axiom reports.", flush=True)
    if args.export:
        export_reference(names, args.export.resolve())


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
