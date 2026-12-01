module

public import LeanEval.Ore.Lie.PSU.Small2.DataStubs
public import LeanEval.Ore.Lie.GLNielsen.FamGe4d
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Two
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Three
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Fam3Main
public import LeanEval.Ore.Lie.GLNielsen.FamGe4e
public import LeanEval.Ore.Lie.PSU.Small2.Q2.Fam2
public import LeanEval.Ore.Lie.PSU.Small2.Q2.GLData3
public import LeanEval.Ore.Lie.PSU.Small2.Q2.GLData2

/-!
# Small-`q` PSU: per-`q` splits of `exists_famPoly` and `glData_small`

(Separate from `DataStubs.lean` to avoid import cycles with the pieces that define the cases.)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2 CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

/-- **P3.** Polynomial families for `m ≥ 4`, `q ≥ 2`, every `σ`-fixed `δ ≠ 0`. -/
theorem exists_famPoly {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 4 ≤ m) {δ : K} (hδ : σ δ = δ) (hδ0 : δ ≠ 0) :
    FamPoly σ m δ := by
  rcases Nat.lt_or_ge q 4 with h4 | h4
  · rcases Nat.lt_or_ge q 3 with h3 | h3
    · exact CFSG.LeanEval.Ore.SUn.Small2.Q2.exists_famPoly_two hσq hσ hK (by omega) hm hδ hδ0
    · exact exists_famPoly_three hσq hσ hK (by omega) hm hδ hδ0
  · exact exists_famPoly_ge4 hσq hσ hK h4 hm hδ hδ0

/-- **S2, S3.** Small Levi blocks `m ∈ {2, 3}`: GL data for every nonscalar `l` with `σ`-fixed
determinant. -/
theorem glData_small {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : m = 2 ∨ m = 3) (l : GL (Fin m) K)
    (hdet : (l : Matrix (Fin m) (Fin m) K).det = σ (l : Matrix (Fin m) (Fin m) K).det)
    (hnc : ∀ a : K, (l : Matrix (Fin m) (Fin m) K) ≠ a • 1) :
    GLData σ m (l : Matrix (Fin m) (Fin m) K) := by
  rcases hm with rfl | rfl
  · rcases Nat.lt_or_ge q 3 with h3 | h3
    · exact CFSG.LeanEval.Ore.SUn.Small2.Q2.glData_two_q2 hσq hσ hK (by omega) l hdet hnc
    · exact glData_two_ge3 hσq hσ hK h3 l hdet hnc
  · rcases Nat.lt_or_ge q 4 with h4 | h4
    · rcases Nat.lt_or_ge q 3 with h3 | h3
      · exact CFSG.LeanEval.Ore.SUn.Small2.Q2.glData_three_q2 hσq hσ hK (by omega) l hdet hnc
      · exact glData_three_q3 (by omega) hσq hσ hK l hdet hnc
    · exact glData_three_ge4 hσq hσ hK h4 l hdet hnc

end CFSG.LeanEval.Ore.SUn.Cell
