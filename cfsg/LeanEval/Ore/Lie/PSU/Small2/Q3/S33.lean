module

public import LeanEval.Ore.Lie.PSU.Small2.Q3.RkCase
public import LeanEval.Ore.Lie.PSU.Small2.Q3.CheckI
public import LeanEval.Ore.Lie.PSU.Small2.Q3.CheckII

/-!
# S3-3: nonscalar `3 × 3` matrices over `F₉` factor as `B * E` with prescribed cyclic classes

`factor3` is the table-independent assembly (cyclic case + rank-one-shift case);
`factor3_I`, `factor3_II` instantiate it with the checked tables for
`f = X³ + 2ω X² + (2+ω) X + 2 = (X - ω)(X² + 2 + ω)` and `g = frev f` resp. `g = (X - ω³) frev ψ₂`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

open Matrix Polynomial CFSG.LeanEval.Ore

variable {K : Type*} [Field K] [CharP K 3]

theorem factor3 [Fintype K] (hK : Fintype.card K = 9) (θ : K) (hθ : θ ^ 2 = θ + 1)
    {p0 d0 f0 f1 f2 g0 g1 g2 : Nat} {ctab rtab : List (List Nat)}
    (hC : CycOK p0 f0 f1 f2 g0 g1 g2 ctab) (hR : RkOK d0 f0 f1 f2 g0 g1 g2 rtab)
    (hp : fe p0 = -(fe f0 * fe g0)) (hd : fe d0 = fe f0 * fe g0) (hd0 : fe d0 ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) K) (hns : ∀ c : K, M ≠ c • (1 : Matrix (Fin 3) (Fin 3) K))
    (hdet : M.det = F9.ev θ hθ (fe f0) * F9.ev θ hθ (fe g0)) :
    ∃ B E : Matrix (Fin 3) (Fin 3) K, M = B * E ∧
      GLCore.IsCyc B (cubic (F9.ev θ hθ (fe f0)) (F9.ev θ hθ (fe f1)) (F9.ev θ hθ (fe f2))) ∧
      GLCore.IsCyc E (cubic (F9.ev θ hθ (fe g0)) (F9.ev θ hθ (fe g1)) (F9.ev θ hθ (fe g2))) := by
  by_cases hc : minpoly K M = M.charpoly
  · refine cyc_case hK θ hθ hC M ⟨rfl, hc⟩ ?_
    rw [hdet, hp, map_neg, map_mul, neg_neg]
  · obtain ⟨c, hc'⟩ := exists_rank_one_shift M hns hc
    refine rk_case hK θ hθ hR hd0 M c hc' ?_
    rw [hdet, hd, map_mul]

/-- case (i): `f = (2,5,6)`, `g = frev f = (2,3,7)`, `det M = 1` -/
theorem factor3_I [Fintype K] (hK : Fintype.card K = 9) (θ : K) (hθ : θ ^ 2 = θ + 1)
    (M : Matrix (Fin 3) (Fin 3) K) (hns : ∀ c : K, M ≠ c • (1 : Matrix (Fin 3) (Fin 3) K))
    (hdet : M.det = F9.ev θ hθ (fe 2) * F9.ev θ hθ (fe 2)) :
    ∃ B E : Matrix (Fin 3) (Fin 3) K, M = B * E ∧
      GLCore.IsCyc B (cubic (F9.ev θ hθ (fe 2)) (F9.ev θ hθ (fe 5)) (F9.ev θ hθ (fe 6))) ∧
      GLCore.IsCyc E (cubic (F9.ev θ hθ (fe 2)) (F9.ev θ hθ (fe 3)) (F9.ev θ hθ (fe 7))) :=
  factor3 hK θ hθ cycI_ok rkI_ok p0I_ok (by decide) (by decide) M hns hdet

/-- case (ii): `f = (2,5,6)`, `g = (1,3,5)`, `det M = -1` -/
theorem factor3_II [Fintype K] (hK : Fintype.card K = 9) (θ : K) (hθ : θ ^ 2 = θ + 1)
    (M : Matrix (Fin 3) (Fin 3) K) (hns : ∀ c : K, M ≠ c • (1 : Matrix (Fin 3) (Fin 3) K))
    (hdet : M.det = F9.ev θ hθ (fe 2) * F9.ev θ hθ (fe 1)) :
    ∃ B E : Matrix (Fin 3) (Fin 3) K, M = B * E ∧
      GLCore.IsCyc B (cubic (F9.ev θ hθ (fe 2)) (F9.ev θ hθ (fe 5)) (F9.ev θ hθ (fe 6))) ∧
      GLCore.IsCyc E (cubic (F9.ev θ hθ (fe 1)) (F9.ev θ hθ (fe 3)) (F9.ev θ hθ (fe 5))) :=
  factor3 hK θ hθ cycII_ok rkII_ok p0II_ok (by decide) (by decide) M hns hdet

end CFSG.LeanEval.Ore.SUn.Small2.Q3
