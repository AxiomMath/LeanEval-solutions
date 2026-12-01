module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Omega
public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3FuseDet

/-!
# ³D₄(3): conjugation of the outer Levi elements `cM` by the inverter

From `OmegaAct hσ n` (`n ρ₁(S) n⁻¹ = ρ₁(J S J⁻¹)`, `n z n⁻¹ = z`) and `z ρ₁(C) z = ρ₁(g C g)`:
`n (cM A)⁻¹ n⁻¹ = cM A'` with `A' = g J A⁻¹ J⁻¹ g` (`OmegaAct.conj_cM`), and `ρ₁(P) cM A ρ₁(P)⁻¹ = cM A''`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedD4 CFSG.ClassicalInvolution.G2D4Models Matrix

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- the action of the inverter on `z` and on the short root groups -/
@[expose] def OmegaAct (n : twistedGroup σ) : Prop :=
  n * tt hσ ⟨0, by decide⟩ (-1) * n⁻¹ = tt hσ ⟨0, by decide⟩ (-1) ∧
  (∀ t : K, n * xx hσ ⟨1, by decide⟩ t * n⁻¹ = yy hσ ⟨1, by decide⟩ (-t)) ∧
  (∀ t : K, n * yy hσ ⟨1, by decide⟩ t * n⁻¹ = xx hσ ⟨1, by decide⟩ (-t))

local notation "gg" => (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K)

/-- `J = [[0,1],[-1,0]]` in `SL₂` -/
@[expose] def Jsl : Matrix.SpecialLinearGroup (Fin 2) K := ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩

theorem Jsl_u (t : K) : Jsl * uSL t = vSL (-t) * Jsl := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Jsl, coe_uSL, coe_vSL, Matrix.mul_apply, Fin.sum_univ_two]

theorem Jsl_v (t : K) : Jsl * vSL t = uSL (-t) * Jsl := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Jsl, coe_uSL, coe_vSL, Matrix.mul_apply, Fin.sum_univ_two]

variable {hσ}

theorem rho_one_eq_slShort (S : Matrix.SpecialLinearGroup (Fin 2) K) :
    rho hσ ⟨1, by decide⟩ S = slShort σ hσ S := rfl

theorem OmegaAct.rho {n : twistedGroup σ} (h : OmegaAct hσ n) (S : Matrix.SpecialLinearGroup (Fin 2) K) :
    n * slShort σ hσ S * n⁻¹ = slShort σ hσ (Jsl * S * Jsl⁻¹) := by
  obtain ⟨-, hx, hy⟩ := h
  have hx' : ∀ c : K, n * slShort σ hσ (uSL c) * n⁻¹ = slShort σ hσ (vSL (-c)) := fun c => hx c
  have hy' : ∀ c : K, n * slShort σ hσ (vSL c) * n⁻¹ = slShort σ hσ (uSL (-c)) := fun c => hy c
  let f : Matrix.SpecialLinearGroup (Fin 2) K →* twistedGroup σ :=
    (MulAut.conj n).toMonoidHom.comp (slShort σ hσ)
  let g : Matrix.SpecialLinearGroup (Fin 2) K →* twistedGroup σ :=
    (slShort σ hσ).comp (MulAut.conj (Jsl : Matrix.SpecialLinearGroup (Fin 2) K)).toMonoidHom
  have key : f = g := by
    apply sl2_hom_ext
    · intro c
      have e1 : f (uSL c) = n * slShort σ hσ (uSL c) * n⁻¹ := rfl
      have e2 : g (uSL c) = slShort σ hσ (Jsl * uSL c * Jsl⁻¹) := rfl
      rw [e1, e2, Jsl_u, mul_inv_cancel_right]
      exact hx' c
    · intro c
      have e1 : f (vSL c) = n * slShort σ hσ (vSL c) * n⁻¹ := rfl
      have e2 : g (vSL c) = slShort σ hσ (Jsl * vSL c * Jsl⁻¹) := rfl
      rw [e1, e2, Jsl_v, mul_inv_cancel_right]
      exact hy' c
  exact DFunLike.congr_fun key S

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
