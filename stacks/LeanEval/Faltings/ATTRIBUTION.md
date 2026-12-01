# Attribution

`LeanEval/Faltings/Mordell/` vendors the Lean files of [AxiomMath/Mordell](https://github.com/AxiomMath/Mordell)
(commit `82a30cb7857f`), the Axiom formalization of the Mordell conjecture, licensed under the Apache
License 2.0 (`LeanEval/Faltings/Mordell/LICENSE`). Changes: module names prefixed with `LeanEval.Faltings.`,
the blueprint tag attribute (`Mordell/Attr.lean` and its `@[faltings …]` uses) removed, the package option
`maxSynthPendingDepth 3` set per file, and any adaptations needed for Mathlib `56a0058` and
AxiomMath/Stacks `c496df0d` (LeanEval's `stacks` configuration).
