# The quadratic cost of a common acyclic phase-type representation

[Read the paper](paper.pdf) · [TeX source](paper/main.tex) · [Calculations](checks/verify.py) · [Lean](lean/Statement.lean)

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

[Statement.lean](lean/Statement.lean) lists the two formal results.

- [Common representation](lean/Coxian/GreedySerial.lean) starts with a
  positive ordered list of rates whose polynomial annihilates the exit
  column. It constructs a common serial list, proves the length bounds
  and verifies the normalized weights and the resolvent identity.
- [Four consecutive tests](lean/Coxian/CubicCut.lean) proves the obstruction
  in Lemma 6.1 after shifting every node by one half. In these coordinates
  the cubic is the difference of the values of $x(x+1/2)^2$ at the variable
  and at the shifted cut.

The spectral reduction, the passage from chains to lists, the limits in
the construction and the matching argument remain in the written proof.

Install [elan](https://lean-lang.org/install/) and run

```sh
(cd lean && lake exe cache get Coxian.lean)
python3 tools/check_lean.py
```

The first command downloads dependencies for Lean 4.37.0. The second
builds the proofs, replays the eight modules with `leanchecker` and
checks that the two statements use only `propext`, `Classical.choice`
and `Quot.sound`. The [Lake manifest](lean/lake-manifest.json) records
the dependency revisions.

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

## Citation and licenses

Niklas Friedrich Gerstner, *The quadratic cost of a common acyclic
phase-type representation*, manuscript, 2026.
[Citation metadata](CITATION.cff) includes the author's ORCID.
When citing a calculation, also give the Git revision.

The paper, figures, TeX and prose are licensed under
[CC BY 4.0](LICENSES/CC-BY-4.0.txt). The code is licensed under
[Apache 2.0](LICENSES/Apache-2.0.txt). See [LICENSE](LICENSE).
