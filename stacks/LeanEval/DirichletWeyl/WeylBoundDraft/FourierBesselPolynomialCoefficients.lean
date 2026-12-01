module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKScaledBandMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticSequenceBound

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.FourierBesselPolynomialCoefficients

open Set FourierBesselCoefficientBounds FourierBesselSpatialJets

/-- Reciprocal-fourth-power original weighted band masses imply a quadratic coefficient bound. -/
theorem exists_quadratic_bound (ν : ℂ) (c : ℤ → ℂ) {M : ℝ}
    (hmass : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ n : ℤ, n≠0 →
      bandMass ν (c n) (frequency n) a ≤ M/a^4) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, n≠0 → ‖c n‖ ≤ C*|(n : ℝ)|^2 := by
  obtain ⟨R,hR,D,hD,hbelow⟩ := BesselKScaledBandMass.exists_lower ν
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  let K : ℝ := |M|/(D*R^4)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  apply QuadraticSequenceBound.exists_bound c R hK
  intro n hn
  let N := |(n : ℝ)|
  have hN : 0 < N := hRpos.trans_le hn
  have hn0 : n≠0 := by intro he; subst n; simp at hn; linarith
  have ha : 0 < R/N := div_pos hRpos hN
  have ha1 : R/N ≤ 1 := (div_le_one hN).mpr hn
  have hm := (hbelow N hN (c n)).trans (hmass (R/N) ha ha1 n hn0)
  have hm' : D*‖c n‖^2 ≤ |M|/(R/N)^4 :=
    hm.trans (div_le_div_of_nonneg_right (le_abs_self M) (by positivity))
  change ‖c n‖^2 ≤ K*N^4
  calc
    _ ≤ (|M|/(R/N)^4)/D := (le_div_iff₀ hD).mpr (by simpa only [mul_comm] using hm')
    _ = _ := by dsimp [K]; field_simp

end DirichletWeylBound.FourierBesselPolynomialCoefficients
