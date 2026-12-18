"""Build the manuscript from the same flat set of files used for submission."""

import argparse
import hashlib
import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / ".build"
PDF = ROOT / "paper.pdf"
RECORD = ROOT / "paper.sha256"

PROBLEMS = re.compile(
    r"Overfull |Underfull |Missing character:|duplicate ignored|multiply defined"
    r"|LaTeX (?:Font )?Warning:|^Package (?!epstopdf\b)\S+ Warning:"
    r"|pdfTeX warning|undefined references|Rerun to get|^!",
    re.IGNORECASE | re.MULTILINE,
)


def sources():
    files = {path.name: path.read_bytes() for path in (ROOT / "paper").glob("*.tex")}
    if "revision.tex" in files:
        raise SystemExit("Remove paper/revision.tex. Only a tagged build adds it.")
    return files


def checksums(files):
    return "".join(
        f"{hashlib.sha256(data).hexdigest()}  {name}\n"
        for name, data in sorted(files.items())
    )


def compile_pdf(files):
    """Compile in a new directory so old aux files cannot resolve a reference."""
    env = dict(
        os.environ,
        openin_any="p",
        openout_any="p",
        SOURCE_DATE_EPOCH="1797552000",
        FORCE_SOURCE_DATE="1",
        TZ="UTC",
        LC_ALL="C",
    )
    command = [
        "pdflatex",
        "-no-shell-escape",
        "-halt-on-error",
        "-file-line-error",
        "-interaction=nonstopmode",
        "-recorder",
        "main.tex",
    ]
    BUILD.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=BUILD) as folder:
        work = Path(folder)
        for name, data in files.items():
            if Path(name).name != name or not name.endswith(".tex"):
                raise SystemExit(f"Unexpected TeX input {name!r}")
            (work / name).write_bytes(data)
        for _ in range(3):
            run = subprocess.run(
                command, check=False, cwd=work, env=env, capture_output=True
            )
            if run.returncode:
                raise SystemExit(
                    (run.stdout + run.stderr).decode(errors="replace")[-3000:]
                )

        log = (work / "main.log").read_text(errors="replace")
        warnings = [line for line in log.splitlines() if PROBLEMS.search(line)]
        if warnings:
            raise SystemExit("\n".join(warnings))

        inputs = (work / "main.fls").read_text(errors="replace").splitlines()
        read = {
            (work / line.removeprefix("INPUT ")).resolve()
            for line in inputs
            if line.startswith("INPUT ") and line.endswith(".tex")
        }
        missing = [name for name in files if (work / name).resolve() not in read]
        if missing:
            raise SystemExit(f"Unused TeX files: {', '.join(sorted(missing))}")

        text = subprocess.check_output(
            ["pdftotext", "-layout", "main.pdf", "-"], cwd=work
        )
        if b"??" in text or not text.strip():
            raise SystemExit("Check the PDF for empty pages or unresolved references.")
        return (work / "main.pdf").read_bytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check", action="store_true", help="verify without overwriting"
    )
    args = parser.parse_args()
    files = sources()
    pdf = compile_pdf(files)
    # TeX distributions can differ. The record binds the distributed PDF to
    # its sources, while the independent build checks that they still compile.
    record = checksums(
        {f"paper/{name}": data for name, data in files.items()}
        | {PDF.name: PDF.read_bytes() if args.check else pdf}
    )
    if args.check:
        if RECORD.read_text() != record:
            raise SystemExit(
                "The manuscript or PDF changed. Rebuild with python tools/build.py."
            )
        print("Source and PDF hashes match. The manuscript also builds from scratch.")
    else:
        PDF.write_bytes(pdf)
        RECORD.write_text(record)
        print(f"Wrote {PDF.name} and {RECORD.name}.")


if __name__ == "__main__":
    main()
