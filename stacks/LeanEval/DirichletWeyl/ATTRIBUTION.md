# Attribution

`LeanEval/DirichletWeyl/Weil/` vendors the modules used here from AxiomMath/Weil
(https://github.com/AxiomMath/Weil, commit 27cdb2049be62ee2911429b47f54774078450e32), licensed under
the Apache License 2.0 (`LeanEval/DirichletWeyl/Weil/LICENSE`). Changes: module names prefixed with
`LeanEval.DirichletWeyl.`, the blueprint tag attribute `Weil.Attr` and its uses removed, file-level
`set_option`s replacing the package's `leanOptions`, and adaptations to Lean v4.35.0, Mathlib
56a00585 and AxiomMath/Stacks c496df0d.

`LeanEval/DirichletWeyl/WeylBoundDraft/` is the AxiomMath DirichletWeylBound draft library (Apache License 2.0),
ported in the same way; per-file provenance is in the file headers.
