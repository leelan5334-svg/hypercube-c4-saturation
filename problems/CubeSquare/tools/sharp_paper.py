"""Read the revised paper and its link targets with pypdf and pdfplumber."""
import argparse
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parents[1]/"交付"))
from check_pdfs import inspect
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("--record",action="store_true")
args=p.parse_args()
file=ROOT/"output/pdf/cube-bounds.pdf"
info,counts=inspect(file.read_bytes(),file.stem,13)
if counts["external"]!=7 or counts["internal"]<48:
    raise ValueError("Check citations and page references")
report="\n".join(info)+"\n"
print(report,end="")
log=ROOT/"verification/sharp-paper.txt"
if args.record:
    log.write_text(report,encoding="utf-8")
elif log.is_file() and log.read_text(encoding="utf-8")!=report:
    raise ValueError("PDF and recorded review differ")
