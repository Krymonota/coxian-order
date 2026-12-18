"""Produce a versioned PDF and the exact TeX inputs that generated it."""

import argparse
import re
import subprocess
from io import BytesIO
from zipfile import ZipFile, ZipInfo

from build import ROOT, checksums, compile_pdf

NAME = "coxian-order"
REPO = f"https://github.com/Krymonota/{NAME}"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def submission(tag, commit):
    archive = git(
        "archive", "--format=zip", commit, "paper", "paper.pdf", "paper.sha256"
    )
    with ZipFile(BytesIO(archive)) as source:
        files = {
            name: source.read(name)
            for name in source.namelist()
            if name.endswith(".tex") or name == "paper.pdf"
        }
        if checksums(files) != source.read("paper.sha256").decode():
            raise SystemExit("The tagged manuscript and PDF do not match paper.sha256.")

    files.pop("paper.pdf")
    if any(not re.fullmatch(r"paper/[a-z][a-z0-9_-]*\.tex", name) for name in files):
        raise SystemExit("Expected a flat directory of TeX files.")
    files = {name.removeprefix("paper/"): data for name, data in files.items()}
    if "revision.tex" in files:
        raise SystemExit("The tag already contains revision.tex.")
    files["revision.tex"] = (
        rf"This version is \href{{{REPO}/tree/{commit}}}"
        rf"{{\texttt{{{tag}}} (commit \texttt{{{commit[:12]}}})}}."
        "\n"
    ).encode()

    data = BytesIO()
    with ZipFile(data, "w") as package:
        for name, content in sorted(files.items()):
            # Fix the timestamps and permissions, including on Windows.
            info = ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            package.writestr(info, content)
    return data.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tag", help="an existing tag such as v1.0.0 at HEAD")
    args = parser.parse_args()
    tag = args.tag
    if not re.fullmatch(r"v[0-9]+\.[0-9]+\.[0-9]+", tag):
        parser.error("Use a tag of the form v1.0.0.")
    commit = (
        git("rev-parse", "--verify", f"refs/tags/{tag}^{{commit}}").decode().strip()
    )
    if commit != git("rev-parse", "HEAD").decode().strip():
        parser.error("Check out the tagged commit before running this script.")

    data = submission(tag, commit)
    # Reopen the submission so a missing input fails here, before upload.
    with ZipFile(BytesIO(data)) as package:
        pdf = compile_pdf({name: package.read(name) for name in package.namelist()})

    base = f"{NAME}-{tag}"
    outputs = {f"{base}-hexagon.zip": data, f"{base}.pdf": pdf}
    folder = ROOT / "dist" / tag
    folder.mkdir(parents=True, exist_ok=True)
    for name, content in outputs.items():
        (folder / name).write_bytes(content)
    (folder / "SHA256SUMS").write_text(checksums(outputs))
    print(f"Built {folder.relative_to(ROOT)} from {commit}.")


if __name__ == "__main__":
    main()
