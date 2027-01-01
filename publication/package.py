"""Build the public PDF, sources and two independently usable supplements."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
paper = root / "publication"
out = paper / "dist"
out.mkdir(exist_ok=True)
prefix = "EDAB_Automatica_"
src = (paper/"EDAB_Manuscript.tex").read_text()
pdf = (paper/"EDAB_Manuscript.pdf").read_bytes()
fig = (paper/"Figure_1.pdf").read_bytes()
assert pdf.startswith(b"%PDF-") and fig.startswith(b"%PDF-")
assert not re.search(r"PROOF(HASH|SHORT)|\\newcommand|\\renewcommand",src)
assert len(re.findall(r"\\begin\{proof\}", src)) == 11
assert src.count(r"\begin{example}") == 4
title = re.search(r"pdftitle=\{(.*?)\}",src)[1]
abstract = src.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0].strip()
keywords = src.split(r"\textbf{Keywords:} ")[1].splitlines()[0].rstrip(".")
caption = src.split(r"\caption{Joint refinement")[1].split(r"}\label{fig:one}")[0]
assert len(abstract.split()) <= 250 and 1 <= len(keywords.split(",")) <= 7
print(len(abstract.split()), "words in the abstract")
metadata = f"""{title}

Kim Phuc Tran
Univ. Lille, ENSAIT, ULR 2461 – GEMTEX – Génie et Matériaux Textiles, F-59000 Lille, France
International Chair in Data Science and Explainable Artificial Intelligence, International Research Institute for Artificial Intelligence and Digital Transformation (IAD), Dong A University, 33 Xo Viet Nghe Tinh Street, Hoa Cuong Ward, Da Nang, Vietnam

Correspondence
kim-phuc.tran@ensait.fr
https://orcid.org/0000-0002-6005-1497
ENSAIT, 2 allée Louise et Victor Champier, BP 30329, 59056 Roubaix Cedex 01, France

Abstract
{abstract}

Keywords
{keywords}

Figure 1. Joint refinement{caption}

Supplementary material S1. Rational computation of the digital actuation budget and optimal bit profiles. The archive includes the Python solver, synthetic systems, independent exhaustive comparisons, numerical records and plotting script. Start with reproduction/README.md.

Supplementary material S2. Lean 4 proofs for the row reduction, residue test, feedback bounds, dyadic cutoff, face test and precision allocation. README.md maps the statements and examples to their Lean declarations. Lean_report.txt records the verification run and the axioms used.

Data and code
https://github.com/kimphuctran/exact-digital-actuation-budgets

Funding
This research received no specific grant from any funding agency in the public, commercial or not-for-profit sectors.

Competing interests
The author declares no competing interests.
"""
def manifest(parts):
    return "".join(f"{sha256(b).hexdigest()}  {n}\n" for n,b in sorted(parts.items())).encode()

def save_zip(label, parts):
    path = out / (prefix + label + ".zip")
    with ZipFile(path,"w") as archive:
        for name, data in sorted(parts.items()):
            info = ZipInfo(name, (2027,1,1,0,0,0))
            info.compress_type = ZIP_DEFLATED
            info.external_attr = (0o100755 if name.endswith(".sh") else 0o100644) << 16
            archive.writestr(info, data)
    with ZipFile(path) as archive:
        assert archive.testzip() is None
        assert set(archive.namelist()) == set(parts)
        assert all(archive.read(k) == v for k,v in parts.items())
    print(path.name, len(parts), "files verified", path.stat().st_size, "bytes")
    return path

def matches(path, suffixes):
    return path.is_file() and path.suffix in suffixes

s1 = {f.relative_to(root).as_posix():f.read_bytes() for folder in ["edab","tests","examples","reproduction"]
      for f in (root/folder).iterdir() if matches(f,{".py",".sh",".json",".csv",".md"})}
s1["figures/Figure_1.pdf"] = fig
s1["Numerical_report.txt"] = (paper/"Numerical_report.txt").read_bytes()
s1["reproduction/SHA256SUMS"] = manifest(s1)
print("Reproduction guide hash", sha256(s1["reproduction/README.md"]).hexdigest())
s2 = {f.name:f.read_bytes() for f in (root/"formal").iterdir()
      if matches(f,{".lean",".toml",".py",".sh",".md"}) or f.name=="lean-toolchain"}
s2["Lean_report.txt"] = (paper/"Lean_report.txt").read_bytes()
report = s2["Lean_report.txt"].decode()
assert "Checked 135 public theorems with dependency reports." in report
printed = {name for f,b in s2.items() if f.endswith(".lean")
           for name in re.findall(r"^#print axioms (\S+)",b.decode(),re.M)}
verified = set(re.findall(r"^'(EDAB\.[^']+)' ",report,re.M))
assert printed == verified and len(verified) == 135
proof_commit = re.search(r"^Source commit\s+([0-9a-f]{40})$",report,re.M)[1]
assert proof_commit in s1["Numerical_report.txt"].decode()
for name, data in s2.items():
    if name not in ("Lean_report.txt", "README.md"):
        assert subprocess.check_output(["git","hash-object","--stdin"],input=data).strip().decode() in report
s2["SHA256SUMS"] = manifest(s2)
sources = {"EDAB_Manuscript.tex":src.encode(), "Figure_1.pdf":fig}
dist = {prefix+"Manuscript.pdf":pdf, "Figure_1.pdf":fig, "Metadata.txt":metadata.encode(),
        "Figure_caption.txt":("Figure 1. Joint refinement"+caption+"\n").encode()}
(out/(prefix+"Manuscript.pdf")).write_bytes(pdf)
for label, contents in [("Source",sources),("S1",s1),("S2",s2)]:
    path = save_zip(label,contents)
    dist[path.name] = path.read_bytes()
    if label in ("S1","S2"):
        with tempfile.TemporaryDirectory() as work:
            with ZipFile(path) as z:
                z.extractall(work)
            checksums = "reproduction/SHA256SUMS" if label=="S1" else "SHA256SUMS"
            subprocess.run(["sha256sum","--quiet","-c",checksums],cwd=work,check=True)
            if label == "S1":
                subprocess.run(["python3","-m","unittest","discover","-s","tests"],cwd=work,check=True)
dist["SHA256SUMS"] = manifest(dist)
bundle = save_zip("Package",dist)
exports = {n:b for n,b in dist.items() if n.startswith(prefix)}
exports[bundle.name] = bundle.read_bytes()
(out/(prefix+"SHA256SUMS.txt")).write_bytes(manifest(exports))
print(manifest(exports).decode())
