# Attribution

* `LeanEval/Chowla/Weil/**` is vendored from [AxiomMath/Weil](https://github.com/AxiomMath/Weil) at commit
  `27cdb2049be62ee2911429b47f54774078450e32` (Apache License 2.0, the AxiomMath Weil authors; see
  `LeanEval/Chowla/Weil/LICENSE`). Only the import closure needed here is included. Changes: module names
  prefixed with `LeanEval.Chowla.`, the blueprint tag attribute (`Weil.Attr`) and its uses removed, the
  package option `maxSynthPendingDepth 3` set per file, and adaptations to Lean v4.35.0, Mathlib
  `56a0058` and AxiomMath/Stacks `c496df0d`.
* `LeanEval/Chowla/ChowlaDraft/**` is the ChowlaDraft library (Apache License 2.0) proving the
  Sawin–Shusterman theorems. Some of its files are adapted from AxiomMath/Weil and from
  [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) commit
  `249571eb177ba5bb5e92afa37fdc881190bee194` (Apache License 2.0, the Tau Ceti contributors); see the
  file headers. Module names are prefixed with `LeanEval.Chowla.`; files depending on the benchmark
  definitions import the trusted `ChallengeDeps` and are therefore ordinary (non-`module`) files.
