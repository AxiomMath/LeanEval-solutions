module

public import LeanEval.Ore.Lie.TrialityD4.ThreeBit3

/-!
# ³D₄(3) bit route, P4a: the Weyl step at the long node
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.RootSystem CFSG.LieType.Universal
  CFSG.LieType.SpecialLinear CFSG.ClassicalInvolution.G2D4Models

/-- the Weyl element of `SL₂` -/
@[expose] def wSL (F : Type) [Field F] : Matrix.SpecialLinearGroup (Fin 2) F :=
  uSL (1 : F) * vSL (-1 : F) * uSL (1 : F)

theorem wSL_conj_diag (F : Type) [Field F] (s : Fˣ) :
    wSL F * glConjSL (CFSG.ClassicalInvolution.G2D4Models.diagGL s) (wSL F)⁻¹ = HSL (s⁻¹) := by
  apply SL2_ext
  all_goals
    simp [wSL, glConjSL_coe, CFSG.ClassicalInvolution.G2D4Models.diagGL, coe_uSL, coe_vSL, coe_HSL, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.SpecialLinearGroup.coe_mul]

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

include hσ in
/-- **Weyl step.** Conjugation by `rho₀(w)` of a torus element acting on the long root group by `s`
multiplies it by `tt₀(s⁻¹)`. -/
theorem weyl_conj_long {T : twistedGroup σ} {s : (fixedField σ)ˣ}
    (hC : ∀ C : Matrix.SpecialLinearGroup (Fin 2) (fixedField σ),
      T * slLong σ hσ C * T⁻¹ = slLong σ hσ (glConjSL (CFSG.ClassicalInvolution.G2D4Models.diagGL s) C)) :
    slLong σ hσ (wSL (fixedField σ)) * T * (slLong σ hσ (wSL (fixedField σ)))⁻¹ =
      tt hσ ⟨0, by decide⟩ s⁻¹ * T := by
  have h1 : T * (slLong σ hσ (wSL (fixedField σ)))⁻¹ * T⁻¹ =
      slLong σ hσ (glConjSL (CFSG.ClassicalInvolution.G2D4Models.diagGL s) (wSL (fixedField σ))⁻¹) := by
    rw [← map_inv]; exact hC _
  calc slLong σ hσ (wSL (fixedField σ)) * T * (slLong σ hσ (wSL (fixedField σ)))⁻¹
      = slLong σ hσ (wSL (fixedField σ)) * (T * (slLong σ hσ (wSL (fixedField σ)))⁻¹ * T⁻¹) * T := by
        group
    _ = _ := by
        rw [h1, ← map_mul, wSL_conj_diag]
        rfl

end CFSG.LeanEval.Ore.TrialityD4Core
