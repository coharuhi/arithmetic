# FiniteBasis

Lean 4.36.0 with its standard library. The main declarations are in the namespace `FiniteBasis.BA.FO`. All main results for this batch are in **[Statements.lean](FiniteBasis/Statements.lean)**. [Open the generated Lean reference](https://raw.githack.com/coharuhi/arithmetic/docs/index.html#module-FiniteBasis.Statements) to follow the definitions and inspect the compiled types. [Tests.lean](Tests.lean) independently checks the main types and includes small examples.

## What Lean proves

| Declaration | Hypothesis | Conclusion |
|---|---|---|
| `adjacentCollapse` | $r > 0$ and every model of $IE_r$ satisfies $IE_{r+1}$ | For each arithmetic model, $IE_r$ is equivalent to full bounded induction. |
| `collapseAt` | The same entailment at $r=s+1$, and a fixed model of $IE_r$ | Every bounded formula is equivalent in this model to an $E_{r+3}$ formula with the same free variable type. The formula may depend on the model. |
| `wilkieEquality` | A finite first-order basis for bounded induction over the arithmetic base | There is a single $d$ for which $\Delta_0(\mathbb N^n)=E_d(\mathbb N^n)$ at every finite arity $n$. |
| `noncollapse` | For every $d$, the unary classes differ | No finite basis exists. |

The base [Ar](FiniteBasis/Language.lean) consists of discretely ordered commutative semirings with least element zero and nonnegative differences. [Syntax.lean](FiniteBasis/Syntax.lean) defines terms, formulas and satisfaction. [Wilkie.lean](FiniteBasis/Wilkie.lean) defines a finite basis as a list of arbitrary first-order sentences whose models over this base are exactly those satisfying bounded induction. The sentences may contain unbounded quantifiers.

A prenex formula starts with an existential block and alternates through negation. Each block has a fixed finite width, a common term bound and an inclusive range. Unused variables and empty blocks allow padding. Induction allows an arbitrary finite tuple of parameters. The relations in the equality of classes are defined without parameters. The level is chosen before both the arity and the relation.

## How to follow the proof

All module names below refer to [FiniteBasis](FiniteBasis). The two ultraproduct constructions serve different purposes.

1. **Formula manipulation.** Language, Normal, Factor, Small and Choice work with predicates on assignments. They handle normal forms, finite parameter dependence, substitution of bounded graphs and bounded choice. Syntax and the theorems `prenex`, `finiteParameters` and `prenexInductionIff` convert between this presentation and explicit formulas with finite blocks and parameters.
2. **A restricted ultrapower.** Ultra proves the ultrafilter extension lemma. Product, Transfer and Induction work in one model of $IE_r$. Functions in the construction have a term bound and an $E_{r+1}$ graph. Bounded choice gives transfer through level $r$ and preserves the induction needed in the new structure.
3. **Finite offers.** Division, Selectors and Tables give arithmetic residue tables. Support, Diagram and Cut show how failure of finite offers would define the standard cut and violate induction at the next level. Game and Extract turn this obstruction into a winning finite family. The final implications do not assume such a family.
4. **Uniform advice and induction.** Advice, Certificate and Complexity select a common suffix before the input is chosen. Representation, Translate and Collapse translate bounded predicates on an interval and then globally. The interval version gives the induction step. The global version gives a formula of level $s+4$ when $r=s+1$.
5. **Finite basis and the standard model.** Family and Los prove transfer for a full ultraproduct of varying models, including unbounded quantifiers. In Statements, `cutoff` rules out a sequence of models satisfying increasingly many induction levels while failing a fixed finite basis. Applying `collapseAt` in the standard model gives `wilkie`. The theorem `wilkieEquality` converts this to an equality of classes and proves its unary contrapositive.

Hull, Prefix, Replay and Composition retain auxiliary and alternative arguments from the project. The main proof does not depend on a replay hypothesis.

## Boundary of the verification

The first result uses semantic entailment. The usual passage to syntactic derivability uses first-order soundness and completeness outside the project. The arithmetic equality in the second result is the descriptive characterization of collapse. Its connection to alternating linear-time machines uses [Krajíček, §3.2, p. 21](https://www2.karlin.mff.cuni.cz/~krajicek/kniha.pdf#page=37) outside Lean. There is no machine simulation in this project.

The uniform Boolean representation across models in Section 5 of the manuscript and the finite evaluator in Section 6 are separate handwritten arguments. The Lean results establish neither an unconditional finite basis nor its impossibility.

## Reproduce the checks

From a clean source copy, run these commands in this directory.

```sh
lake build
lake env lean -DwarningAsError=true Tests.lean
lake env lean Audit.lean
```

For the full check, run `bash verify.sh`. This includes the commands above. It needs Bash 4 or later, Python 3, and the tools and source files in the full Lean 4.36.0 Linux release.

- [Audit.lean](Audit.lean) lists 41 targets, including every theorem in the batch statement file. The script permits only `propext`, `Classical.choice` and `Quot.sound`.
- The bundled LeanChecker source replays the project. The script exports the targets and their dependencies with `leanexport`. [check_export.py](check_export.py) checks that the export contains all audited proofs.
- Lean's kernel and the independent checker Nanoda check the export. The script removes its temporary export and configuration on exit.

The [workflow](../.github/workflows/lean.yml) saves the log as the `lean-logs` artifact. The replay uses the LeanChecker source shipped with the pinned release. When renaming modules in an existing checkout, run `lake clean` before verification to remove obsolete build products.

## How to inspect the documentation

[Docs.lean](Docs.lean) imports the project, reads each declaration’s source range from Lean and pretty-prints the elaborated type. The [generator](../tools/docs.py) combines this information with Lean’s resolved references from the build’s `.ilean` files. It extracts statements and proofs directly from the matching source files. The axiom panels come from the same run’s `#print axioms` output. Source positions refer to the commit checked by the workflow.

Open [adjacentCollapse](https://raw.githack.com/coharuhi/arithmetic/docs/index.html#FiniteBasis.BA.FO.adjacentCollapse) and follow `PrenexInduction` to `Ind` to inspect induction itself. In [wilkieEquality](https://raw.githack.com/coharuhi/arithmetic/docs/index.html#FiniteBasis.BA.FO.wilkieEquality), follow `FiniteBasisExists` to `models` and `Form.sat` to inspect the interpretation of a finite basis. [The link test](../tools/check_docs.py) checks these paths on every build.
