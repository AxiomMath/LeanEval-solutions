module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Data
public import LeanEval.Ore.Lie.TrialityD4.RoutePTwFilt
public import LeanEval.Ore.Lie.TrialityD4.RoutePTwTorusZ

/-!
# ³D₄(3) route P, piece (c): `q3_fpf`

For `M` with `det M = -1` and `Q3FpfM σ M`, and `A = diag(-1,1) M ∈ SL₂(K)`, the Levi element
`c = tt₀(-1) · ρ₁(A)` of `Levi hσ ⟨1⟩` (`ρ₁` the short `SL₂(K)`, `tt₀(-1) = z` acting on it as
conjugation by `diag(-1,1)`, so `c` "is" `M`) centralises no `y ≠ 1` of `Rad ⟨1⟩` or
`NegRad ⟨1⟩`.  Proof: base change to `D₄(L)` (`q3_field_data`, `fpf_L`); base change is injective.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Adjoint CFSG.LieType.Steinberg.TwistedD4 CFSG.LeanEval.Ore.TrialityD4Core.UW
  CFSG.LeanEval.Ore.TrialityD4Core.Bridge

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- the Levi element attached to `A = diag(-1,1) M` -/
@[expose] def cM (A : Matrix.SpecialLinearGroup (Fin 2) K) : twistedGroup σ :=
  tt hσ ⟨0, by decide⟩ (-1) * rho hσ ⟨1, by decide⟩ A

theorem wt_lvl_one : wt (lvlHom ⟨1, by decide⟩) = wN := by
  refine AddMonoidHom.ext fun α => ?_
  exact TorusZ.proj_zero α

include hσ in
theorem rad_eq_radGe : Rad (σ := σ) ⟨1, by decide⟩ = RadGe ⟨1, by decide⟩ 1 := by
  obtain ⟨⟨FR, hFR⟩, -⟩ := radFilt_tw hσ ⟨1, by decide⟩
  rw [← FR.first, hFR]

include hσ in
theorem negRad_eq_negRadGe : NegRad (σ := σ) ⟨1, by decide⟩ = NegRadGe ⟨1, by decide⟩ 1 := by
  obtain ⟨-, ⟨FN, hFN⟩⟩ := radFilt_tw hσ ⟨1, by decide⟩
  rw [← FN.first, hFN]

theorem coe_cM (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    ((cM hσ A : twistedGroup σ) : adjointGroup d4 K) =
      torusElement d4 K (nd 2) (-1) * ((slShort σ hσ A : twistedGroup σ) : adjointGroup d4 K) := by
  rw [cM, Subgroup.coe_mul]
  congr 1
  exact coe_slLong_HSL_neg_one hσ

/-- **Piece (c): fixed-point-freeness of the outer Levi element.** -/
theorem q3_fpf (hneg : ¬ IsSquare (-1 : K)) (h2 : (2 : K) ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) K} (hM : M.det = -1) (hfpf : Q3FpfM σ M)
    {A : Matrix.SpecialLinearGroup (Fin 2) K}
    (hA : (A : Matrix (Fin 2) (Fin 2) K) = !![-1, 0; 0, 1] * M) :
    (∀ y ∈ Rad (σ := σ) ⟨1, by decide⟩, cM hσ A * y = y * cM hσ A → y = 1) ∧
      (∀ y ∈ NegRad (σ := σ) ⟨1, by decide⟩, cM hσ A * y = y * cM hσ A → y = 1) := by
  obtain ⟨L, _, _, f, μ, Q0, Q1, Q3, ν0, ν1, ν3, h2L, hμ, e0, e1, e3, hfp⟩ :=
    q3_field_data σ hneg h2 hM hfpf hA
  have hc : bcA f ((cM hσ A : twistedGroup σ) : adjointGroup d4 K) =
      torusElement d4 L (nd 2) (-1) * (psi d4 L (nd 0) (Matrix.SpecialLinearGroup.map f A) *
        psi d4 L (nd 1) (Matrix.SpecialLinearGroup.map (f.comp σ) A) *
        psi d4 L (nd 3) (Matrix.SpecialLinearGroup.map (f.comp (σ.comp σ)) A)) := by
    rw [coe_cM, map_mul, bcA_torusElement, bcA_slShort, psiS_apply]
    congr 2
    exact Units.ext (by simp)
  have key : ∀ (e : (Fin d4.rank → ℤ) →+ ℤ), (e = wN ∨ e = -wN) → ∀ y : twistedGroup σ,
      (y : adjointGroup d4 K) ∈ UW K e 1 → cM hσ A * y = y * cM hσ A → y = 1 := by
    intro e he y hy hcy
    have h := fpf_L h2L hμ e0 e1 e3 hfp e he (bcA f y) (bcA_UW f e 1 hy) (by
      rw [← hc, ← map_mul, ← map_mul, ← Subgroup.coe_mul, ← Subgroup.coe_mul, hcy])
    have : (y : adjointGroup d4 K) = 1 := bcA_injective f (by rw [h, map_one])
    exact Subtype.ext this
  refine ⟨fun y hy hcy => key wN (Or.inl rfl) y ?_ hcy,
    fun y hy hcy => key (-wN) (Or.inr rfl) y ?_ hcy⟩
  · rw [rad_eq_radGe hσ] at hy
    have := radGe_coe_mem ⟨1, by decide⟩ le_rfl hy
    rwa [wt_lvl_one] at this
  · rw [negRad_eq_negRadGe hσ] at hy
    have := negRadGe_coe_mem ⟨1, by decide⟩ le_rfl hy
    have hw : wt (-lvlHom ⟨1, by decide⟩) = -wN := by
      refine AddMonoidHom.ext fun α => ?_
      change -(proj α ⟨0, by decide⟩) = -(α (nd 2))
      rw [TorusZ.proj_zero]
    rwa [hw] at this

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
