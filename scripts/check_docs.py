"""Check the repository's Markdown links and tables with the standard library.

Run from any directory. Supports a source ZIP as well as a Git checkout.
"""
from collections import Counter
from functools import cache
from os.path import abspath
from pathlib import Path
import re
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
LINK = re.compile(r"!?\[[^\]\n]*\]\(([^)\n]+)\)")
FENCE = re.compile(r"^\s*(`{3,}|~{3,})")
HEADER = re.compile(r"^#{1,6}\s+(.+)$")
PIPE = re.compile(r"(?<!\\)\|")


def visible_lines(path):
    fence = None
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        match = FENCE.match(line)
        if fence:
            if match and match[1].startswith(fence):
                fence = None
        elif match:
            fence = match[1]
        else:
            yield number, line.rstrip()
    if fence:
        raise ValueError(f"Unclosed code block in {path.relative_to(ROOT)}")


def anchors(lines):
    # The guides use ATX headings. Preserve repeated spaces as repeated hyphens.
    names = set()
    counts = Counter()
    for _, line in lines:
        match = HEADER.match(line)
        if not match:
            continue
        title = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", match[1])
        key = re.sub(r"[^\w -]", "", title.strip().lower()).replace(" ", "-")
        slug = key
        while slug in names:
            counts[key] += 1
            slug = f"{key}-{counts[key]}"
        names.add(slug)
    return names


@cache
def children(directory):
    return {p.name for p in directory.iterdir()}


def exact_path(path):
    """Catch case errors even on a case-insensitive workstation."""
    here = ROOT
    for part in path.relative_to(ROOT).parts:
        if not here.is_dir() or part not in children(here):
            return False
        here /= part
    return here.exists()


def main():
    paths = set(ROOT.glob("*.md"))
    for folder in ("articles", "docs", "Logics", "compat", "verification", "scripts"):
        paths.update((ROOT / folder).rglob("*.md"))
    documents = {p: list(visible_lines(p)) for p in sorted(paths)}
    headings = {p: anchors(lines) for p, lines in documents.items()}
    errors = []
    links = 0
    graph = {p: set() for p in paths}
    for path, lines in documents.items():
        columns = None
        for n, line in lines:
            location = f"{path.relative_to(ROOT)}:{n}"
            row = line.strip()
            if row.startswith("|") and row.endswith("|"):
                width = len(PIPE.split(row)) - 2
                if columns is None:
                    columns = width
                if width != columns:
                    errors.append(f"{location}: {width} table cells, expected {columns}")
            else:
                columns = None
            for match in LINK.finditer(line):
                url = urlsplit(match[1].strip().strip("<>"))
                if url.scheme in ("http", "https", "mailto"):
                    continue
                links += 1
                if url.scheme or url.netloc or url.path.startswith(("/", "\\")):
                    errors.append(f"{location}: nonportable link {match[1]}")
                    continue
                target = Path(abspath(path.parent / unquote(url.path))) if url.path else path
                if not target.is_relative_to(ROOT) or not target.resolve().is_relative_to(ROOT):
                    errors.append(f"{location}: link outside repository {match[1]}")
                    continue
                if not exact_path(target):
                    errors.append(f"{location}: missing target {match[1]}")
                    continue
                if target in documents:
                    graph[path].add(target)
                    if url.fragment and unquote(url.fragment) not in headings[target]:
                        errors.append(f"{location}: unknown section {match[1]}")
    # Contributor instructions are an independent entry point.
    pending = [ROOT / "README.md", ROOT / "AGENTS.md"]
    visited = set()
    while pending:
        doc = pending.pop()
        if doc not in graph:
            errors.append(f"Missing entry point {doc.name}")
            continue
        if doc in visited:
            continue
        visited.add(doc)
        pending.extend(graph.get(doc, ()))
    for path in sorted(paths - visited):
        errors.append(f"{path.relative_to(ROOT)}: no path from a documentation entry point")
    for error in errors:
        print(error, file=sys.stderr)
    print(f"Checked {len(paths)} Markdown files and {links} local links. Issues: {len(errors)}.")
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
