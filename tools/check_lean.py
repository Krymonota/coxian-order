"""Build the formal proofs, replay them and check the axioms of the selected results."""

import subprocess
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"
RESULTS = (
    "Coxian.Greedy.common_serial",
    "Coxian.Greedy.common_serial_paths",
    "Coxian.Greedy.uniform_resolvent_paths",
    "Coxian.Greedy.uniform_mixtures_paths",
    "Coxian.Cut.extra_count",
)
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def main():
    subprocess.run(["lake", "build"], cwd=LEAN, check=True)
    subprocess.run(["lake", "env", "leanchecker", "-v", "Coxian"], cwd=LEAN, check=True)
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "Statement.lean"],
        cwd=LEAN,
        text=True,
        stdout=subprocess.PIPE,
        check=False,
    )
    print(result.stdout, end="")
    result.check_returncode()
    expected = [f"'{name}' depends on axioms: {AXIOMS}" for name in RESULTS]
    if result.stdout.strip().splitlines() != expected:
        raise SystemExit("Unexpected axiom report for the selected results.")


if __name__ == "__main__":
    main()
