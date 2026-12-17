#!/usr/bin/env python3
"""Fail unless every `#print axioms` result uses only propext, Classical.choice, Quot.sound."""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
text = re.sub(r"\s+", " ", open(sys.argv[1], encoding="utf-8").read())
results = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
bad = [(n, a) for n, a in results if set(x.strip() for x in a.split(",") if x.strip()) - ALLOWED]
for n, a in bad:
    print(f"{n}: [{a}]")
print(f"{len(results)} declarations checked, {len(bad)} with non-standard axioms")
sys.exit(1 if bad or not results else 0)
