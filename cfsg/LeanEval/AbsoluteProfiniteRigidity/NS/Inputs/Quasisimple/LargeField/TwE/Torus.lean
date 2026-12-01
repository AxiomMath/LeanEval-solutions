module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.TwE.Basic

/-!
# Node `lf-TwE-torus`: additivity of relative root elements and the rank-one torus action

All via `orbitRankOneHomFixed : SL2 (F_a) →* C` (`sl2Upper ↦ fixedOrbitX`, `sl2Lower ↦ fixedOrbitY`,
`sl2Diag ↦ fixedOrbitH`).
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.TwE

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial NikolovSegal.Quasisimple.LargeField

variable {t : TwistTag} {K : Type} [Field K] [Finite K] {σ : K ≃+* K}

theorem sl2Diag_mul_lower (F : Type) [Field F] (u : Fˣ) (c : F) :
    sl2Diag F u * sl2Lower F c = sl2Lower F (((u⁻¹ : Fˣ) : F) ^ 2 * c) * sl2Diag F u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  field_simp

theorem twRoot_eq (sg : Bool) (a : Fin t.foldedTag.rank) (c : TwF t K σ a) :
    twRoot t K σ sg a c = orbitRankOneHomFixed t K σ.toRingHom a
      (if sg then sl2Lower _ c else sl2Upper _ c) := by
  cases sg
  · exact (orbitRankOneHomFixed_sl2Upper a c).symm
  · exact (orbitRankOneHomFixed_sl2Lower a c).symm

theorem twRoot_add (sg : Bool) (a : Fin t.foldedTag.rank) (c c' : TwF t K σ a) :
    twRoot t K σ sg a (c + c') = twRoot t K σ sg a c * twRoot t K σ sg a c' := by
  rw [twRoot_eq, twRoot_eq, twRoot_eq, ← map_mul]
  cases sg
  · simp only [Bool.false_eq_true, if_false]; rw [sl2Upper_add]
  · simp only [if_true]; rw [sl2Lower_add]

theorem twRoot_zero (sg : Bool) (a : Fin t.foldedTag.rank) :
    twRoot t K σ sg a 0 = 1 := by
  rw [twRoot_eq]
  cases sg
  · simp only [Bool.false_eq_true, if_false]; rw [sl2Upper_zero, map_one]
  · simp only [if_true]; rw [sl2Lower_zero, map_one]

theorem twRoot_neg (sg : Bool) (a : Fin t.foldedTag.rank) (c : TwF t K σ a) :
    (twRoot t K σ sg a c)⁻¹ = twRoot t K σ sg a (-c) := by
  rw [inv_eq_iff_mul_eq_one, ← twRoot_add, add_neg_cancel, twRoot_zero]

theorem twRoot_inj_prod (sg : Bool) (a : Fin t.foldedTag.rank) :
    ∀ {n : ℕ} (f : Fin n → TwF t K σ a), prodFin (fun i => twRoot t K σ sg a (f i)) =
      twRoot t K σ sg a (∑ i, f i)
  | 0, f => by simp [prodFin, twRoot_zero]
  | n + 1, f => by
    have ih := twRoot_inj_prod sg a (fun i : Fin n => f i.succ)
    simp only [prodFin, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, twRoot_add] at ih ⊢
    rw [ih]

/-- (`lf-TwE-torus`) The rank-one torus acts on `X_a`/`Y_a` by `lam²`. -/
theorem tw_torus (sg : Bool) (a : Fin t.foldedTag.rank) (lam : (TwF t K σ a)ˣ) :
    ∃ h : TwC t K σ, ∀ c : TwF t K σ a,
      h * twRoot t K σ sg a c * h⁻¹ = twRoot t K σ sg a (((lam : TwF t K σ a)) ^ 2 * c) := by
  cases sg
  · refine ⟨orbitRankOneHomFixed t K σ.toRingHom a (sl2Diag _ lam), fun c => ?_⟩
    rw [twRoot_eq, twRoot_eq, ← map_inv, ← map_mul, ← map_mul]
    simp only [Bool.false_eq_true, if_false]
    congr 1
    rw [mul_inv_eq_iff_eq_mul, sl2Diag_mul_upper]
  · refine ⟨orbitRankOneHomFixed t K σ.toRingHom a (sl2Diag _ lam⁻¹), fun c => ?_⟩
    rw [twRoot_eq, twRoot_eq, ← map_inv, ← map_mul, ← map_mul]
    simp only [if_true]
    congr 1
    rw [mul_inv_eq_iff_eq_mul, sl2Diag_mul_lower, inv_inv]

end NikolovSegal.Quasisimple.LargeField.TwE
