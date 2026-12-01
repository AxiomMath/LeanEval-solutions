module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.ModeUniqueness
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistedHeckeRecurrence
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothInfinityCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeBesselCoefficientRelation

set_option maxSynthPendingDepth 3

/-!
# Hecke eigenvalue of the Gauss twist, via Fourier modes

Helper lemmas for `POS.twistL2_hecke`: the modes of `twistL2` at `∞`, the signed recurrence of
`ρ_F(n) = χ(n) ρ_u(n)`, linearity of modes, and the conclusion `T_p F = μ F` from uniqueness
(`POS.eq_zero_of_modes`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open MeasureTheory CompactQuotientL2 CuspFourierMode EffectiveNebentypus AutomorphicLaplacian
open PrimeHeckeFourierPoints
variable {q : ℕ} [NeZero q]

/-- Modes are additive (a.e. in the height). -/
theorem mode_add {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (f g : DomainL2 r) (n : ℤ) :
    mode χ (f + g) 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      fun y => mode χ f 1 n y + mode χ g 1 n y := by
  have hh := OriginalPrimeHeckeFourier.mode_ae (CuspidalZeroMode.measurable_representative χ (f + g))
    ((CuspidalZeroMode.measurable_representative χ f).add (CuspidalZeroMode.measurable_representative χ g))
    (CuspidalZeroMode.representative_add χ f g) n
  filter_upwards [hh, OriginalPrimeHeckeFourier.integrable_line_ae χ f,
    OriginalPrimeHeckeFourier.integrable_line_ae χ g] with y h1 hf hg
  simp only [OriginalPrimeHeckeFourier.mode_eq]
  rw [h1]
  exact PeriodicFourierTransfer.coeff_add hf hg n

/-- The modes of the Gauss twist at `∞`: `ρ_F(n) · K`-profile, for every `n : ℤ`. -/
theorem twist_mode (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
    (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (twistL2 χ u lam he)
      =ᵐ[volume] OriginalGaussTwist.function χ u lam he) (n : ℤ) :
    mode (1 : DirichletCharacter ℂ (q*q)) (twistL2 χ u lam he) 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      fun y => OriginalSignedTwistedCoefficients.coefficient χ u lam he n *
        OriginalPoincareBessel.profile (Complex.sqrt (1/4 - (lam:ℂ))) n y := by
  have h1 := SmoothInfinityCoefficient.ae_original (1 : DirichletCharacter ℂ (q*q)) (twistL2 χ u lam he)
    _ (OriginalGaussTwist.continuous χ u lam he) hrep n
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with y hy hyp
  rw [hy]
  exact OriginalGaussTwistFourier.coefficient χ u lam he hc hχ n hyp

/-- Signed Hecke recurrence of the twisted coefficients `ρ_F(n) = χ(n) ρ_u(n)`. -/
theorem twist_recurrence (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
    (p : ℕ) [Fact p.Prime] (hpq : p.Coprime q) (μ : ℝ)
    (hT : χ (p : ZMod q) • PrimeHeckeL2.operator p hpq χ u.val = (μ:ℂ) • u.val)
    (n : ℤ) (hn : n ≠ 0) :
    (μ:ℂ) * OriginalSignedTwistedCoefficients.coefficient χ u lam he n =
      OriginalSignedTwistedCoefficients.coefficient χ u lam he ((p:ℤ) * n) +
        (if (p:ℤ) ∣ n then OriginalSignedTwistedCoefficients.coefficient χ u lam he (n / (p:ℤ)) else 0) := by
  have hp0 := HeckeCharacterTwist.character_ne_zero χ hpq
  have hraw : PrimeHeckeL2.operator p hpq χ u.val = ((χ (p:ZMod q))⁻¹ * (μ:ℂ)) • u.val := by
    have hh := congrArg (fun v => (χ (p:ZMod q))⁻¹ • v) hT
    simpa only [smul_smul, inv_mul_cancel₀ hp0, one_smul] using hh
  have hr := OriginalHeckeCoefficients.recurrence χ u lam he p hpq _ hraw n hn
  rw [MulChar.inv_apply_eq_inv'] at hr
  unfold OriginalSignedTwistedCoefficients.coefficient
  push_cast
  rw [map_mul]
  by_cases hd : (p:ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hd
    have hpz : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hdiv : (p:ℤ) * m / (p:ℤ) = m := Int.mul_ediv_cancel_left _ hpz
    rw [hdiv] at hr ⊢
    rw [if_pos (dvd_mul_right _ _)] at hr ⊢
    push_cast
    rw [map_mul]
    simp only [← mul_assoc] at hr ⊢
    have ha : χ (p:ZMod q) * (χ (p:ZMod q))⁻¹ = 1 := mul_inv_cancel₀ hp0
    linear_combination (χ (p:ZMod q) ^ 2 * χ (m : ZMod q)) * hr +
      (-(μ:ℂ) * χ (p:ZMod q) * χ (m : ZMod q) * OriginalHeckeCoefficients.coefficient χ u lam he (p * m) +
        χ (m : ZMod q) * OriginalHeckeCoefficients.coefficient χ u lam he m *
          (χ (p:ZMod q) * (χ (p:ZMod q))⁻¹ + 1)) * ha
  · rw [if_neg hd, mul_zero, add_zero] at hr
    rw [if_neg hd, add_zero]
    have ha : χ (p:ZMod q) * (χ (p:ZMod q))⁻¹ = 1 := mul_inv_cancel₀ hp0
    linear_combination (χ (p:ZMod q) * χ (n : ZMod q)) * hr +
      (-(μ:ℂ) * χ (n : ZMod q) * OriginalHeckeCoefficients.coefficient χ u lam he n) * ha

end DirichletWeylBound.POS
