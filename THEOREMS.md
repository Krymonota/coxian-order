# The quadratic cost of a common acyclic phase-type representation

1. [How many stages suffice for all starting states?](#result-common-bound)
2. [How much can sharing one chain cost?](#result-exact-family)
3. [Can the matrix give a sharper bound than the number of states alone?](#result-row-bound)
4. [What if different starts can reach different groups?](#result-restricted-starts)

<a name="result-common-bound"></a>

## One chain for every start

**Assumptions.** Take a continuous-time Markov chain with $n$ transient states and a transient subgenerator with real spectrum. One acyclic chain must reproduce all absorption time laws. Each initial distribution on the transient states may use its own mixture of starting stages.

**Result.** A single chain with at most $n\lceil n/2\rceil$ transient states suffices. If some starting state requires at least $n$ holding times before absorption, the bound improves to $\lfloor(n+1)^2/4\rfloor$.

**Scope.** The leading constant in the worst case is not settled.

<details>
<summary>Proof idea</summary>

Build one list of rates for the coordinate starts. Linearity then covers every mixture of those starts.

</details>

[Original statement](paper/intro.tex) · `th:upper`

<a name="result-exact-family"></a>

## The cost of sharing a chain

**Assumptions.** For each integer $n\ge4$, the paper constructs an irreducible rational transient subgenerator $T_n$ with distinct real eigenvalues and one exit state. Each start is a probability distribution on its transient states. A common acyclic chain uses the same transition rates for all starts.

**Result.** For **30 states**, fitting the hardest start on its own takes **56 stages**. Two starts can require **80** together. Nine can force **162**, which suffices for all possible starts.

For the whole family, each start separately needs fewer than $2n$ stages. The exact number for all starts together is

$$
2+\left\lfloor\frac{n^2+2n+3(n\bmod 2)}{6}\right\rfloor.
$$

It takes at least $\lfloor(n-1)/3\rfloor$ suitably chosen starts to force the full cost, and that many suffice.

**Scope.** These values are worst cases over starting distributions on the constructed family. A specified set of starts can cost less. Other generators of the same size can give different answers.

<details>
<summary>Proof idea</summary>

Each group of states can force extra stages. For $p$ starts, take the largest $p$ group costs, or all costs if there are fewer groups. Add their sum to $n$.

The groups correspond to sizes $n,n-3,\ldots$ down to 4, 5 or 6. A group at size $m\ge7$ costs $2\lfloor(m-3)/2\rfloor$ extra stages. The last group costs $m-2$.

</details>

### Does the result apply?

**Case 1.** For the 30-state example in Table 1, one starting distribution is specified.

**Claim.** An acyclic chain with at most 56 stages can reproduce all the requested laws.

<details>
<summary>Show the answer</summary>

**Supported.** The largest minimum size over all single starts is 56. This includes mixtures.

</details>

**Case 2.** For the 30-state example in Table 1, all 30 coordinate starts are required on one chain.

**Claim.** An acyclic chain with at most 56 stages can reproduce all the requested laws.

<details>
<summary>Show the answer</summary>

**Refuted.** A chain for all coordinate starts also works for their mixtures. This requires 162 stages.

</details>

**Case 3.** For the 30-state example in Table 1, two starting distributions are requested. They are unspecified and may coincide.

**Claim.** An acyclic chain with at most 56 stages can reproduce all the requested laws.

<details>
<summary>Show the answer</summary>

**Undetermined.** Repeated starts require at most 56 stages. Some pairs require 80. The number of requests alone does not distinguish them.

</details>

[Original statement](paper/intro.tex) · `th:profile`

<a name="result-row-bound"></a>

## An upper bound from signs

**Assumptions.** For a transient subgenerator $T$ with real spectrum put $b=-T\mathbf{1}$. List the $d$ roots of the least common denominator of $(zI-T)^{-1}b$ in increasing order with multiplicities.

- Starting with $b$, apply $T-\lambda I$ successively for the first $d-1$ roots. In coordinate $i$ count the runs $h_i$ of negative signs after deleting zeros.
- Let $r_i$ count the holds on a shortest path from $i$ to absorption, including the last hold.

**Result.** A common list of rates suffices with length at most

$$
d+\sum_{i=1}^{n}\min\left\lbrace h_i,\left\lfloor\frac{d-r_i}{2}\right\rfloor\right\rbrace.
$$

**Scope.** This bounds the construction. It need not give the shortest possible list.

<details>
<summary>Proof idea</summary>

Try the next required node. If the updated column would have a negative entry, insert a node that takes one positive entry exactly to zero and charge the extra step to that row.

</details>

[Original statement](paper/greedy.tex) · `th:greedy`

<a name="result-restricted-starts"></a>

## When starts have different choices

**Assumptions.** Consider the specially constructed $n$-state chains, $n\ge4$. Each of $p\ge1$ starts may mix states within its own nonempty set of allowed groups. A group added at size $m\ge7$ costs $2\lfloor(m-3)/2\rfloor$. The initial group of size 4, 5 or 6 costs its size minus two.

**Result.** The chains can be chosen so that the worst common size is $n+M$, where $M$ is the maximum total group cost of a matching between starts and allowed groups. No start or group can occur twice in the matching.

**Scope.** This is a maximum over the allowed starts. A particular choice of mixtures may need fewer stages.

<details>
<summary>Proof idea</summary>

A matched start can force the cost of its group at a designated state. Matching counts any group at most once.

</details>

[Original statement](paper/construction.tex) · `th:groups`

## What was checked

The [formal upper bound](lean/Coxian/Mixtures.lean) starts with the matrix and constructs a common list for all starting distributions. The [path argument](lean/Coxian/PathBound.lean) proves the sharper row estimate. The [formalization record](formalization.yaml) identifies the part of the lower bound proved in Lean. The [calculations](checks/verify.py) cover the finite examples. The [written proof in version 2](https://hexagonmath.org/2612.03885v2) explains why the transforms determine the absorption laws and gives the residue calculation, limiting construction and matching argument for the lower bound.
