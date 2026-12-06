#!/usr/bin/env python3
"""Apply corrections.patch to the LaTeX source of arXiv:2007.01409v6.

    python3 apply_patch.py corrections.patch <directory>

<directory> holds the source as arXiv serves it, unpacked. The script changes it in place into the
source of the corrected copy, and checks the SHA-256 of every file before and after.

The patch holds only the text that the corrections insert. Text that they delete is given by its
length, so the patch repeats no text of the paper. The patch has a section for each file that the
corrections change or add. A section starts with the line

    === <file> <SHA-256 of the file in the arXiv source, or "new"> <SHA-256 of the corrected file>

and is followed by its changes, in increasing order. A change is the line

    @@ <line> <column> <deleted> <inserted>

followed by <inserted> bytes, the inserted text, and a line break. It deletes <deleted> bytes of
the arXiv file from byte <column> of line <line> on (both counted from 1), and inserts the text
there. A file that the corrections add is one change "@@ 1 1 0 <inserted>". Lines before the first
section that start with # are comments.
"""
import hashlib
import sys
from pathlib import Path


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def parse(patch):
    """The sections of the patch: (file, source hash, result hash, [(line, column, deleted, text)])."""
    data = patch.read_bytes()
    pos = 0

    def line():
        nonlocal pos
        end = data.find(b"\n", pos)
        if end < 0:
            sys.exit(f"{patch}: the patch ends without a line break")
        text, pos = data[pos:end], end + 1
        return text

    while data.startswith(b"#", pos):
        line()
    sections = []
    while pos < len(data):
        head = line().split()
        if len(head) != 4 or head[0] != b"===":
            sys.exit(f"{patch}: byte {pos}: expected a line '=== <file> <hash> <hash>'")
        name, source, result = (h.decode() for h in head[1:])
        if "/" in name or name.startswith("."):
            sys.exit(f"{patch}: bad file name {name!r}")
        changes = []
        while data.startswith(b"@@ ", pos):
            at_line, column, deleted, inserted = (int(x) for x in line().split()[1:])
            text, pos = data[pos:pos + inserted], pos + inserted
            if len(text) != inserted or line() != b"":
                sys.exit(f"{patch}: the inserted text of a change in {name} has the wrong length")
            changes.append((at_line, column, deleted, text))
        sections.append((name, source, result, changes))
    return sections


def apply(changes, old):
    """`old` with the changes made, last change first so that the positions hold."""
    starts = [0]
    for piece in old.splitlines(keepends=True):
        starts.append(starts[-1] + len(piece))
    new = old
    end = len(old)
    for at_line, column, deleted, text in reversed(changes):
        if not 1 <= at_line <= len(starts) or column < 1:
            sys.exit(f"change at line {at_line}, column {column} is outside the file")
        start = starts[at_line - 1] + column - 1
        if start + deleted > end:
            sys.exit(f"change at line {at_line}, column {column} overlaps the next change")
        new = new[:start] + text + new[start + deleted:]
        end = start
    return new


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    patch, directory = Path(sys.argv[1]), Path(sys.argv[2])
    for name, source, result, changes in parse(patch):
        path = directory / name
        if source == "new":
            if path.exists():
                sys.exit(f"{name}: the corrections add this file, but the source already has it")
            old = b""
        else:
            old = path.read_bytes()
            if sha256(old) != source:
                sys.exit(f"{name}: not the file of arXiv:2007.01409v6 (SHA-256 {sha256(old)})")
        data = apply(changes, old)
        if sha256(data) != result:
            sys.exit(f"{name}: the corrected file has SHA-256 {sha256(data)}, expected {result}")
        path.write_bytes(data)
        print(f"{'added' if source == 'new' else 'corrected'} {name}")


if __name__ == "__main__":
    main()
