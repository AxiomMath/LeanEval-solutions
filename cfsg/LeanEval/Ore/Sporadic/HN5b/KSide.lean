module

public import LeanEval.Ore.Sporadic.HN5b.Interface

/-!
# HN-5b, K′ side (worker 7bad322d, branch s-HN-2HS): the obligations

`xw` is a word in `k1, k2` (see `kev`) whose class in `Kp` fuses to the HN-class 5B (the unique `2.HS.2`-class
with centraliser order 2000 and element order 5), and `rep5bw` is the HN-C word of the 5B representative
(HNData/reps.csv, over `a0,a0⁻¹,a1,a1⁻¹`).
-/

public section

namespace HN5b

open CFSG.Sporadic.HNSchreier

/-- (7bad322d) the fusing class representative, as a word in `k1, k2` -/
@[expose] def xw : List ℕ := [0,2,2,2,0,2,2,2,0,2,2,2,0,2,2,2]   -- (k1 k2^3)^4

/-- (HN-C 7235ace5, HNData/reps.csv) the 5B representative of the class partition: row 5b of reps.csv (s-HN-cls @c458dfe3), 38 letters -/
@[expose] def rep5bw : List ℕ :=
  [3,0,2,0,3,0,3,0,3,0,2,0,3,0,3,0,2,0,3,0,2,0,3,0,3,0,3,0,2,0,3,0,3,0,2,0,2,0]

end HN5b
