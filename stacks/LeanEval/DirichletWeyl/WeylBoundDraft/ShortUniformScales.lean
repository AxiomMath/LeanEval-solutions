module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortUniformRescale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortUniformScales
open DyadicPoisson DyadicRescale NormalizedMinusEstimate ShortUniformRescale

lemma qT_one {q : ℕ} [NeZero q] {T : ℝ} (hT : 1 ≤ T) : 1 ≤ (q : ℝ)*T := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  nlinarith

lemma height_le {q : ℕ} [NeZero q] {T : ℝ} (hT : 1 ≤ T) : T ≤ (q : ℝ)*T := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  nlinarith

lemma radius_one {Q L : ℝ} (hQ : 1 ≤ Q) (hL : 0 ≤ L) : 1 ≤ Q^(3*L) :=
  Real.one_le_rpow hQ (by positivity)

lemma power_le_radius {Q L : ℝ} (hQ : 1 ≤ Q) (hL : 0 ≤ L) : Q^L ≤ Q^(3*L) :=
  Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

lemma volume_bound {Q L : ℝ} (hQ : 1 ≤ Q) (n : DyadicSeries.Scale)
    (hn : ∀ i, scales n i ≤ Q^L) : volumeScale n ≤ Q^(3*L) := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have h0 := (scales_pos n 0).le
  have h1 := (scales_pos n 1).le
  have h2 := (scales_pos n 2).le
  calc
    _ ≤ Q^L*Q^L*Q^L := by unfold volumeScale; gcongr <;> exact hn _
    _ = Q^(3*L) := by rw [← Real.rpow_add hQ0,← Real.rpow_add hQ0]; congr 1; ring

lemma sqrt_volume_bound {Q L : ℝ} (hQ : 1 ≤ Q) (_hL : 0 ≤ L) (n : DyadicSeries.Scale)
    (hn : ∀ i, scales n i ≤ Q^L) : Real.sqrt (volumeScale n) ≤ Q^(3*L) := by
  have hs := sqrt_volume_one n
  have hsq := Real.sq_sqrt (volumeScale_pos n).le
  have hv := volume_bound hQ n hn
  nlinarith

lemma argument_bounds {Q L c : ℝ} (hQ : 1 ≤ Q) (hL : 0 ≤ L) (hc : 1 ≤ c)
    (hcQ : c ≤ Q^L) (n : DyadicSeries.Scale) (hn : ∀ i, scales n i ≤ Q^L) :
    (Q^(3*L))⁻¹ ≤ argumentScale n c ∧ argumentScale n c ≤ Q^(3*L) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hR0 : 0 < Q^(3*L) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hQ) _
  constructor
  · calc
      _ ≤ c⁻¹ := (inv_le_inv₀ hR0 hc0).mpr (hcQ.trans (power_le_radius hQ hL))
      _ ≤ argumentScale n c := by unfold argumentScale; rw [inv_eq_one_div]; gcongr; exact sqrt_volume_one n
  · exact (div_le_self (Real.sqrt_nonneg _) hc).trans (sqrt_volume_bound hQ hL n hn)

lemma combine_powers {Q T L : ℝ} (hQ : 1 ≤ Q) (hT : 0 ≤ T) (hTQ : T ≤ Q) (k : ℕ) :
    (Q^(3*L))^(2*k+1)*T^(k+3) ≤ Q^(3*L*(2*k+1)+(k+3)) := by
  have hQ0 := zero_lt_one.trans_le hQ
  calc
    _ ≤ (Q^(3*L))^(2*k+1)*Q^(k+3) := by gcongr
    _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_mul hQ0.le,← Real.rpow_natCast,← Real.rpow_add hQ0]; push_cast; rfl

end DirichletWeylBound.ShortUniformScales
