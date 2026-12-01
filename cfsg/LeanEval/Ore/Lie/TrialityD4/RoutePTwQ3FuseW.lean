module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Fuse

/-!
# ³D₄(3): conjugation of `cM` by the inverter and by `ρ₁(P)`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedD4 CFSG.ClassicalInvolution.G2D4Models Matrix

variable {K : Type} [Field K] {σ : K →+* K} {hσ : ∀ c, σ (σ (σ c)) = c}

local notation "gg" => (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K)

theorem OmegaAct.conj_cM {n : twistedGroup σ} (h : OmegaAct hσ n)
    (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    ∃ A' : Matrix.SpecialLinearGroup (Fin 2) K,
      (A' : Matrix (Fin 2) (Fin 2) K) = gg * ((Jsl * A⁻¹ * Jsl⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) * gg ∧ n * (cM hσ A)⁻¹ * n⁻¹ = cM hσ A' := by
  obtain ⟨C', hC'c, hC'⟩ := z_conj hσ (Jsl * A⁻¹ * Jsl⁻¹)
  refine ⟨C', hC'c, ?_⟩
  have hz := h.1
  have hzi := z_inv hσ
  have hr := h.rho A⁻¹
  unfold cM
  change n * (tt hσ ⟨0, by decide⟩ (-1) * slShort σ hσ A)⁻¹ * n⁻¹ =
    tt hσ ⟨0, by decide⟩ (-1) * slShort σ hσ C'
  have e1 : slShort σ hσ (Jsl * A⁻¹ * Jsl⁻¹) * tt hσ ⟨0, by decide⟩ (-1) =
      tt hσ ⟨0, by decide⟩ (-1) * slShort σ hσ C' := by
    rw [← hC', hzi]
    calc slShort σ hσ (Jsl * A⁻¹ * Jsl⁻¹) * tt hσ ⟨0, by decide⟩ (-1)
        = (tt hσ ⟨0, by decide⟩ (-1) * tt hσ ⟨0, by decide⟩ (-1)) *
            slShort σ hσ (Jsl * A⁻¹ * Jsl⁻¹) * tt hσ ⟨0, by decide⟩ (-1) := by rw [z_sq hσ, one_mul]
      _ = _ := by group
  calc n * (tt hσ ⟨0, by decide⟩ (-1) * slShort σ hσ A)⁻¹ * n⁻¹
      = (n * slShort σ hσ A⁻¹ * n⁻¹) * (n * tt hσ ⟨0, by decide⟩ (-1) * n⁻¹) := by
        rw [_root_.mul_inv_rev, hzi, ← map_inv]; group
    _ = _ := by rw [hr, hz, e1]

theorem rho_conj_cM (P A : Matrix.SpecialLinearGroup (Fin 2) K) :
    ∃ A'' : Matrix.SpecialLinearGroup (Fin 2) K,
      (A'' : Matrix (Fin 2) (Fin 2) K) = (gg * (P : Matrix (Fin 2) (Fin 2) K) * gg) * (A : Matrix (Fin 2) (Fin 2) K) *
        ((P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) ∧
      slShort σ hσ P * cM hσ A * (slShort σ hσ P)⁻¹ = cM hσ A'' := by
  obtain ⟨P', hP'c, hP'⟩ := z_conj hσ P
  refine ⟨P' * A * P⁻¹, ?_, ?_⟩
  · simp only [Matrix.SpecialLinearGroup.coe_mul, hP'c]
  · have hzi := z_inv hσ
    unfold cM
    change slShort σ hσ P * (tt hσ ⟨0, by decide⟩ (-1) * slShort σ hσ A) * (slShort σ hσ P)⁻¹ =
      tt hσ ⟨0, by decide⟩ (-1) * slShort σ hσ (P' * A * P⁻¹)
    have e : slShort σ hσ P * tt hσ ⟨0, by decide⟩ (-1) = tt hσ ⟨0, by decide⟩ (-1) * slShort σ hσ P' := by
      rw [← hP', hzi]
      calc slShort σ hσ P * tt hσ ⟨0, by decide⟩ (-1)
          = (tt hσ ⟨0, by decide⟩ (-1) * tt hσ ⟨0, by decide⟩ (-1)) * slShort σ hσ P *
              tt hσ ⟨0, by decide⟩ (-1) := by rw [z_sq hσ, one_mul]
        _ = _ := by group
    calc slShort σ hσ P * (tt hσ ⟨0, by decide⟩ (-1) * slShort σ hσ A) * (slShort σ hσ P)⁻¹
        = (slShort σ hσ P * tt hσ ⟨0, by decide⟩ (-1)) * slShort σ hσ A * (slShort σ hσ P)⁻¹ := by group
      _ = _ := by rw [e]; simp [map_mul, map_inv, mul_assoc]

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
