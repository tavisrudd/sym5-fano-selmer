"""Rebuild the guide in isolation for make visual or make visual-update."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCE = Path("selmer_visual_proof.tex")
PDF = SOURCE.with_suffix(".pdf")
PAGES = ROOT / "pages"


def run(work, *args):
    result = subprocess.run(args, cwd=work, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, errors="replace")
    if result.returncode:
        raise SystemExit(result.stdout[-1500:])
    return result.stdout


def build(work):
    shutil.copyfile(ROOT / SOURCE, work / SOURCE)
    for _ in range(2):
        run(work, "pdflatex", "-interaction=nonstopmode", "-halt-on-error",
            "-file-line-error", SOURCE)
    log = (work / SOURCE.with_suffix(".log")).read_text(errors="replace")
    warnings = [line for line in log.splitlines() if re.search(
        r"Overfull|LaTeX .*Warning:|Package .* Warning:|Missing character:", line)]
    if warnings:
        raise SystemExit("\n".join(warnings[:10]))
    count = int(re.search(r"^Pages:\s+(\d+)", run(work, "pdfinfo", PDF), re.M)[1])
    run(work, "pdftoppm", "-r", "180", "-png", PDF, "page")
    # Poppler pads page numbers to the width of the last page.
    images = {int(p.stem.split("-")[1]): p for p in work.glob("page-*.png")}
    if set(images) != set(range(1, count + 1)):
        raise SystemExit(f"Expected a PNG for each of {count} PDF pages")
    return {ROOT / PDF: work / PDF,
            **{PAGES / f"page-{n}.png": p for n, p in images.items()}}


def deliver(outputs, update):
    surplus = set(PAGES.iterdir()) - outputs.keys() if PAGES.is_dir() else set()
    for path in sorted(surplus):
        if not (update and path.is_file() and re.fullmatch(r"page-\d+\.png", path.name)):
            raise SystemExit(f"Unexpected file in pages/ directory: {path.name}")
    if update:
        PAGES.mkdir(exist_ok=True)
        for dest, src in outputs.items():
            shutil.copyfile(src, dest)
        for path in surplus:
            path.unlink()
    else:
        for dest, src in outputs.items():
            if not dest.is_file() or dest.read_bytes() != src.read_bytes():
                raise SystemExit(f"Missing or stale {dest.relative_to(ROOT)}")
    print("Updated" if update else "Reproduced", PDF, "and", len(outputs) - 1, "pages")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        deliver(build(Path(directory)), args.update)
