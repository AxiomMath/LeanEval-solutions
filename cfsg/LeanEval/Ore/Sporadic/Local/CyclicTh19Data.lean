module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlpInputs

/-!
SLP (registers 0 = a, 1 = b, ATLAS standard generators of Th = corpus `seedA`, `seedB`) for a
normaliser witness of a Sylow 19-subgroup: register 30 is `y` of order 19, register 46 is `x` with
`x y = y ^ 2 x`. Generated with GAP/AtlasRep (`numerics/spor-cyclic/th19.g`): the ATLAS program
for the maximal subgroup L2(19):2 (`ThG1-max12W1`), then words for a Sylow 19 element and an
element of its normaliser 19:18 inside it.
-/

public section

namespace CFSG.LeanEval.Ore.Cyclic.Th19

open CFSG.SectionRank.Native

@[expose] def prog19 : List Op :=
  [.mul 0 1 2, .mul 2 1 3, .mul 2 3 4, .mul 2 4 5, .pow 6 5 6, .pow 6 3 7, .pow 18 7 8,
    .mul 8 6 9, .mul 9 7 10, .mul 2 2 11, .pow 18 11 12, .mul 12 0 13, .mul 13 11 14,
    .mul 14 10 15, .mul 15 14 16, .mul 16 10 17, .mul 17 14 18, .mul 18 10 19, .mul 19 14 20,
    .pow 2 10 21, .mul 20 21 22, .mul 22 14 23, .mul 23 10 24, .mul 24 14 25, .pow 2 10 26,
    .mul 25 26 27, .mul 27 14 28, .mul 28 10 29, .mul 29 14 30, .mul 14 10 31, .mul 31 14 32,
    .pow 2 10 33, .mul 32 33 34, .mul 34 14 35, .mul 35 10 36, .mul 36 14 37, .pow 2 10 38,
    .mul 37 38 39, .mul 39 14 40, .mul 40 10 41, .mul 41 14 42, .pow 2 10 43, .mul 42 43 44,
    .mul 44 14 45, .mul 45 10 46]

end CFSG.LeanEval.Ore.Cyclic.Th19
