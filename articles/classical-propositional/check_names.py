"""Check the Lean declarations printed in Appendix B. Run after lake build."""
from pathlib import Path
import re
import subprocess
import sys

ARTICLE = Path(__file__).resolve().parent
ROOT = ARTICLE.parents[1]
TABLE = ARTICLE / "sections" / "b-lean-names.tex"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def declarations():
    names = {}
    for i, row in enumerate(TABLE.read_text(encoding="utf-8").splitlines(), 1):
        if r"\leanname{" not in row:
            continue
        cells = row.split("&")
        if len(cells) != 4:
            raise ValueError(f"Check the columns at line {i}")
        printed = re.findall(r"\\leanname\{([^}]+)\}", cells[2])
        if not printed:
            raise ValueError(f"No declaration at line {i}")
        for name in printed:
            if not name.startswith("PWS."):
                name = "PWS.LKStar." + name
            names.setdefault(name, i)
    if not names:
        raise ValueError("No declarations found")
    return names


def check(names, output):
    reports = re.findall(
        r"'([^\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        output,
    )
    if [name for name, _ in reports] != list(names):
        missing = set(names) - {name for name, _ in reports}
        raise ValueError(f"Unexpected Lean output. Missing reports for {sorted(missing)}")
    used = set()
    for name, axioms in reports:
        found = {s.strip() for s in axioms.split(",") if s.strip()}
        if found - ALLOWED:
            raise ValueError(f"{name} at line {names[name]} uses {found - ALLOWED}")
        used |= found
    print(f"Checked {len(names)} distinct declarations. Axioms used: {', '.join(sorted(used))}.")


def main():
    names = declarations()
    program = (
        "import ProofsWithoutSyntax\n"
        "import ProofsWithoutSyntax.LKStarG6Cost\n"
        "import ProofsWithoutSyntax.LKStarCarbone\n\n"
        + "".join(f"#print axioms {name}\n" for name in names)
    )
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT, input=program,
        encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        return result.returncode
    check(names, result.stdout)
    return 0


if __name__ == "__main__":
    sys.exit(main())
