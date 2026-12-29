"""Check public entry points and direct project imports without requiring Lake.

This checks the repository's ordinary one-module-per-line import headers.
Lean remains authoritative for elaboration and nonstandard import syntax.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
IMPORT = re.compile(r"^(?:(?:public|meta)\s+)*import\s+([\w.]+)\b", re.MULTILINE)
ENTRY = "Hilbert24"
OLD = "ProofsWithoutSyntax"
PROP = ENTRY + ".Classical.Propositional"
FIRST = ENTRY + ".Classical.FirstOrder"
SHARED = ENTRY + ".Shared"
COMPARISONS = ENTRY + ".Comparisons"


def within(name, package):
    return name == package or name.startswith(package + ".")


def imports(path):
    # Ignore examples inside module comments, including nested Lean block comments.
    lines = []
    depth = 0
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        if not depth and line.strip() and not line.lstrip().startswith(("--", "/-")):
            if not IMPORT.match(line) and line.strip() not in ("module", "prelude"):
                break
        if not depth and IMPORT.match(line):
            lines.append(line)
        for token in re.findall(r"/-|-/|--", line):
            if token == "--" and not depth:
                break
            if token == "/-":
                depth += 1
            elif token == "-/" and depth:
                depth -= 1
    return set(IMPORT.findall("\n".join(lines)))


def check(root):
    modules = {}
    for package in (ENTRY, OLD):
        for path in [root / (package + ".lean"), *(root / package).rglob("*.lean")]:
            if path.is_file():
                name = ".".join(path.relative_to(root).with_suffix("").parts)
                modules[name] = path
    # One independent entry point per logic. The propositional entry must
    # continue to expose the complete historical umbrella.
    for source, target in ((ENTRY, PROP), (ENTRY, FIRST), (PROP, OLD)):
        if source not in modules or target not in imports(modules[source]):
            yield f"{source} must import {target}"
    for name, path in modules.items():
        if within(name, OLD):
            continue
        for other in sorted(imports(path)):
            if not (within(other, ENTRY) or within(other, OLD)):
                continue
            if other not in modules:
                yield f"{name} imports missing module {other}"
            if name == ENTRY or within(name, COMPARISONS):
                continue
            if within(name, SHARED):
                allowed = within(other, SHARED)
            elif within(name, PROP) and within(other, OLD):
                allowed = True
            else:
                branch = ".".join(name.split(".")[:3])
                allowed = within(other, branch) or within(other, SHARED)
            if not allowed:
                yield f"{name} crosses a logic boundary by importing {other}"


if __name__ == "__main__":
    errors = list(check(ROOT))
    for message in errors:
        print(message, file=sys.stderr)
    print(f"Checked Hilbert24 entry points and direct project imports. Issues: {len(errors)}.")
    sys.exit(int(bool(errors)))
