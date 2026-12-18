# The quadratic cost of a common acyclic phase-type representation

[Read the paper](paper.pdf) · [TeX source](paper/main.tex) · [Calculations](checks/verify.py) · [Lean](lean/Statement.lean)

[Theorems and proof ideas](THEOREMS.md) · [Machine-readable index](theorems.json)

[Hexagon preprint 2612.03885v2](https://hexagonmath.org/2612.03885v2) · 18 December 2026

A job can return to an earlier stage of service. Suppose we want the same
distribution of completion times in a model that only moves forward.
How many stages do we need if several types of job must share the rates?

[Appendix B](paper/seven.tex) gives a seven-state example. Eleven stages
suffice for any one starting distribution, even a mixture. Starts at
states 0 and 3 together require thirteen. You can inspect the exact
generator and its exit rates with

```sh
python3 checks/seven.py
```

## Checking the calculations

From the repository root, run

```sh
python3 checks/verify.py
```

The Python scripts use only the standard library. They were tested
with Python 3.15.3. Keep assertions enabled.

The [five-state calculation](checks/five.py) checks where the CA-I
algorithm stops. The [initial matrices](checks/seeds.py) and the
[seven-state example](checks/seven.py) use rational intervals. No sign
is inferred by rounding a decimal approximation. The seven-state check
enumerates all 127 nonempty subsets of states. Four inequalities between
columns handle the infinitely many possible mixtures.

[Coefficient calculations](checks/coefficients.py) expand the polynomial
in Section 7 for initial sizes 4 through 60. [Order calculations](checks/orders.py)
check the recurrence up to 500 states, the 30-state example and the two
matchings in Figure 1. The proofs for arbitrary sizes are in the paper.

## Which part is formal?

The Lean proof starts with a matrix. It gives one sorted list of rates
for every starting distribution. For each distribution the same weights
work at every nonnegative argument of the Laplace transform.

| Argument in the paper | Lean proof | Literature Link |
| --- | --- | --- |
| [Upper bounds for every start](paper/intro.tex) | [States](lean/Coxian/FromMatrix.lean) and [mixtures](lean/Coxian/Mixtures.lean) | [Uniform bound](literature-links/uniform-upper.json) |
| [Bound from the coefficient rows](paper/greedy.tex) | [Construction](lean/Coxian/GreedySerial.lean) and [shortest paths](lean/Coxian/PathBound.lean) | [Greedy bound](literature-links/greedy-bound.json) |
| [Four consecutive tests](paper/lower.tex) | [Four-test obstruction](lean/Coxian/CubicCut.lean) | [Cut obstruction](literature-links/cut-obstruction.json) |

The matrix must have nonnegative off-diagonal entries, nonpositive row
sums and real, strictly negative eigenvalues. The paper explains how
the transform identity gives equality of absorption laws and how to
choose a least denominator. For the lower bound, Lean starts after the
residue reduction. The construction by limits and the matching argument
are on paper. The [formalization record](formalization.yaml) gives the
assumptions of each result.

Install [elan](https://lean-lang.org/install/) and run

```sh
(cd lean && lake exe cache get Coxian.lean)
python3 tools/check_lean.py
```

The first command downloads dependencies for Lean 4.37.0. The second
builds the proofs, replays all 12 library modules with `leanchecker` and
checks the axioms of the five statements listed in
[Statement.lean](lean/Statement.lean). They use only `propext`,
`Classical.choice` and `Quot.sound`. The [Lake manifest](lean/lake-manifest.json)
records the dependency revisions.

## Rebuilding the paper

Use pdfLaTeX with Latin Modern, the usual AMS packages, `mathtools`,
`geometry`, `microtype`, `booktabs`, `fancyhdr` and `hyperref`.
The build also calls `pdftotext` from Poppler.

```sh
python3 tools/build.py --check
```

This compiles [main.tex](paper/main.tex) in an empty directory and
checks the distributed PDF and its sources against [paper.sha256](paper.sha256).
Different TeX installations can produce different PDF bytes. To
replace the PDF and refresh the hashes after an edit, omit `--check`.

For a tagged version, check out that tag and run
`python3 tools/release.py v1.0.0`, substituting the actual tag.
The script writes a source ZIP, a PDF built from that ZIP and their
checksums to `dist/<tag>/`. The ZIP contains only the TeX files.
The PDF links to the exact commit. The script publishes nothing.

## Using the theorem index

The [guide](THEOREMS.md) is ready to read. To find the original TeX
or try a case before seeing its answer, use [theorems.json](https://www.npmjs.com/package/@krymonota/theorems-json)
with Node.js 24 or later.

```sh
npm install --global --ignore-scripts @krymonota/theorems-json@1.0.0
theorems list --locate
theorems cases exact-family --questions-only
theorems cases exact-family
```

After editing [the index](theorems.json), rebuild the guide and run
the same check as the [GitHub Action](.github/workflows/check.yml).

```sh
theorems render > THEOREMS.md
theorems check --guide THEOREMS.md --complete
```

The check compares each theorem with the local TeX and the guide with
the index. Review the summaries and the source revision separately.

## Citation and licenses

Niklas Friedrich Gerstner, *The quadratic cost of a common acyclic
phase-type representation*,
[Hexagon 2612.03885v2](https://hexagonmath.org/2612.03885v2), 18 December 2026.
[Citation metadata](CITATION.cff) includes the author's ORCID.
The [source revision for v2](https://github.com/Krymonota/coxian-order/tree/681fb986e29a99e9beae6fa04cb50f0e6fd66649)
includes the calculations and Lean proofs.
[Version 1](https://hexagonmath.org/2612.03885v1) and its
[source revision](https://github.com/Krymonota/coxian-order/tree/75edf8968c97dec1c073f1c8c75b02b34aa4b1bf) remain available.

The paper, figures, TeX and prose are licensed under
[CC BY 4.0](LICENSES/CC-BY-4.0.txt). The code is licensed under
[Apache 2.0](LICENSES/Apache-2.0.txt). See [LICENSE](LICENSE).
