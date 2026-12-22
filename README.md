# Arithmetic

[![Lean verification and docs](https://github.com/coharuhi/arithmetic/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/coharuhi/arithmetic/actions/workflows/lean.yml)

Research on weak arithmetic, with Lean proofs and working papers.

**[Browse the Lean proofs](https://coharuhi.github.io/arithmetic/)** · [Browse on GitHub](https://github.com/coharuhi/arithmetic/tree/docs) · [Verification runs](https://github.com/coharuhi/arithmetic/actions/workflows/lean.yml)

Follow a linked name in a statement to its definition. Open **Proof** for the Lean argument, **Lean type** for the elaborated type, or **Axioms** for the dependencies of an audited theorem. The source links point to the exact commit used to generate the page. Press `/` to search.

## Results by batch

| Batch | Main statements | Paper | Verification |
|---|---|---|---|
| 01 · Adjacent collapse for bounded induction | [Statements.lean](lean/FiniteBasis/Statements.lean) | [PDF](papers/adjacent-collapse/Adjacent-collapse.pdf) · [TeX](papers/adjacent-collapse/Adjacent-collapse.tex) | [Proof guide](lean/README.md) |

### 01 · Adjacent collapse for bounded induction

All nine results and corollaries are in **[one Lean file](lean/FiniteBasis/Statements.lean)**. Start with these two.

- **[Adjacent collapse](https://coharuhi.github.io/arithmetic/#FiniteBasis.BA.FO.adjacentCollapse).** For $r > 0$, if every model of $IE_r$ satisfies $IE_{r+1}$, the models of $IE_r$ are exactly the models of $I\Delta_0$. This includes the case $r=1$.
- **[Wilkie’s implication](https://coharuhi.github.io/arithmetic/#FiniteBasis.BA.FO.wilkieEquality).** If a finite list of first-order sentences axiomatizes $I\Delta_0$ over the arithmetic base, one level $d$ works for all finite arities. That is, $\Delta_0(\mathbb N^n)=E_d(\mathbb N^n)$ for every $n$.

The first result uses semantic entailment. The second uses the arithmetic characterization of linear-time hierarchy collapse. First-order completeness and the machine characterization are external to this development. Section 7 of the paper gives the precise scope. **Whether a finite basis exists remains open in this work.**

## Reproduce the checks and documentation

Use the full Lean Linux release pinned in [lean-toolchain](lean/lean-toolchain), Bash and Python 3. From the repository root, run

```bash
set -o pipefail
bash lean/verify.sh 2>&1 | tee lean/verification.log
python3 tools/docs.py
python3 tools/check_docs.py
```

Open `site/index.html` locally. The [workflow](.github/workflows/lean.yml) checks the proofs on pushes and pull requests. After a successful build of `main`, it publishes the [proof browser](https://coharuhi.github.io/arithmetic/) on GitHub Pages. The [docs branch](https://github.com/coharuhi/arithmetic/tree/docs) provides the same main statements with expandable proofs and links to the definitions on GitHub. A [standalone copy](https://raw.githubusercontent.com/coharuhi/arithmetic/docs/index.html) is available for offline review.

## Adding a batch

Keep the proofs in their own module directory under `lean/FiniteBasis/`. Collect the public theorems in that directory’s `Statements.lean`, import it in [FiniteBasis.lean](lean/FiniteBasis.lean), and include each result in [Audit.lean](lean/Audit.lean). The documentation generator discovers these modules and uses their Lean module headings for the index. Give each paper its own directory under `papers/` and add a row above.

The papers and proofs were developed with substantial assistance from an OpenAI model. The correspondence between formal statements and the intended mathematics merits independent review.
