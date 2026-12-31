"""Inspect the actual kernel dependency reports, including every public theorem."""
from pathlib import Path
import re

allowed = {"Classical.choice", "propext", "Quot.sound"}
reports = {}
for path in sorted(Path(".").glob("*.lean")):
    ns = "EDAB." + path.stem + "."
    text = path.read_text()
    decls = {ns+n for n in re.findall(r"^theorem\s+([^\s({\[]+)",text,re.M)}
    if not decls:
        raise SystemExit(f"No public theorems found in {path}")
    shown = set(re.findall(r"^#print axioms (\S+)",text,re.M))
    if shown != decls:
        raise SystemExit(f"Unmatched declarations or requests in {path}: {decls ^ shown}")
    log = Path(str(path)+".log").read_text()
    found = {}
    for name,deps in re.findall(r"'(EDAB\.[^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log):
        terms = {x.strip() for x in deps.split(",") if x.strip()}
        if terms - allowed:
            raise SystemExit(f"Unexpected dependencies in {name}: {terms-allowed}")
        found[name] = sorted(terms)
    if set(found) != decls:
        raise SystemExit(f"Missing dependency output for {decls ^ set(found)}")
    if "declaration uses 'sorry'" in log:
        raise SystemExit(f"Placeholder in {path}")
    reports.update(found)
    print(path, len(decls), "checked")
print("Checked",len(reports),"public theorems with dependency reports.")
