#!/usr/bin/env python3
"""Check axiom sets and altered public signatures after building the Lean package."""
from pathlib import Path
import re
import subprocess as sp
import tempfile

names = set('''Erdos44.smallerSummands_card
Erdos44.smallerSummands_cover
Erdos44.repeatedEnds_card
Erdos44.extension_of_cover
Erdos44.sidonMod_of_differences
Erdos44.anchors_card
Erdos44.cover_with_anchors
Erdos44.modular_extension_of_cover
Erdos44.modular_extension
Erdos44.linked_cover
Erdos44.modular_extension_of_links'''.split())
standard = {"propext", "Classical.choice", "Quot.sound"}
source = Path("Audit.lean").read_text(encoding="utf-8")


def run(path):
    return sp.run(["lean", "-j1", "-s65536", "-DwarningAsError=true", str(path)],
                  text=True, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=300)


result = run("Audit.lean")
print(result.stdout, end="")
if result.returncode:
    raise SystemExit("positive control failed")
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
if len(rows) != len(names) or {n for n, _ in rows} != names:
    raise SystemExit("incomplete axiom reports")
if any(not set(s.split(", ")) <= standard for n, s in rows):
    raise SystemExit("unexpected axioms")
for label, old, new in [
    ("smallerSummands_card", "≤ (conflicts A B).card", "< (conflicts A B).card"),
    ("smallerSummands_cover", "Covers A B (smallerSummands A B)", "Covers A B (smallerSummands B A)"),
    ("repeatedEnds_card", "≤ A.card.choose 2", "< A.card.choose 2"),
    ("extension_of_cover", "S ∩ Icc 1 N = A", "S ∩ Icc 1 N = B"),
    ("sidonMod_of_differences", "SidonMod L B", "SidonMod (L+1) B"),
    ("anchors_card", "≤ A.card", "< A.card"),
    ("cover_with_anchors", "Covers A B (D ∪ anchors L A B)", "Covers A B D"),
    ("modular_extension_of_cover", "B.card ≤ S.card", "B.card < S.card"),
    ("modular_extension", "B.card ≤ S.card", "B.card < S.card"),
    ("linked_cover", "P.card ≤ (conflicts A B).card", "P.card < (conflicts A B).card"),
    ("modular_extension_of_links", "P.card ≤ S.card", "P.card < S.card"),
]:
    start = source.index(f"theorem {label} ")
    end = source.index("\n\n", start)
    declaration = source[start:end]
    if declaration.count(old) != 1:
        raise SystemExit(f"ambiguous mutation for {label}")
    with tempfile.TemporaryDirectory(dir=".") as d:
        path = Path(d, "Control.lean")
        changed = source[:start] + declaration.replace(old, new) + source[end:]
        path.write_text(changed, encoding="utf-8")
        bad = run(path)
        message = bad.stdout.lower()
        if bad.returncode != 1 or "type mismatch" not in message or "unknown" in message:
            print(bad.stdout)
            raise SystemExit(f"unexpected result for {label}")
        print(f"Rejected altered interface: {label}")
