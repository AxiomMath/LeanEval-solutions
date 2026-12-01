module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Strict-threshold slack and degree/exponent bookkeeping for rational residue changes. -/

namespace ChowlaAndTwinPrimeOverFqT

/-- Offset degree ratio after a rational-residue change of variables. -/
noncomputable def rationalAffineOffsetRatio (A H θ : ℝ) : ℝ := max A (H+2*θ)/(1-θ)

/-- Multiplier degree ratio after a rational-residue change of variables. -/
noncomputable def rationalAffineMultiplierRatio (H θ : ℝ) : ℝ := (H+θ)/(1-θ)

/-- At zero perturbation the transformed sharp degree threshold is exactly the original one. -/
theorem rationalAffine_sharp_max_zero (A H : ℝ) :
    max (1+2*rationalAffineMultiplierRatio H 0)
      (rationalAffineOffsetRatio A H 0+rationalAffineMultiplierRatio H 0) =
        max (1+2*H) (A+H) := by
  simp only [rationalAffineMultiplierRatio, rationalAffineOffsetRatio, mul_zero, add_zero,
    sub_zero, div_one]
  rcases le_total A H with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [max_eq_left h]

/-- Any strict sharp square threshold persists under a sufficiently small positive
rational-residue perturbation. The coefficient may in particular be `p*k*exp 1`. -/
theorem exists_rational_affine_parameter_slack (A H c q : ℝ)
    (hq : (c*max (1+2*H) (A+H))^2 < q) :
    ∃ θ : ℝ, 0<θ ∧ θ<1/4 ∧
      (c*max (1+2*rationalAffineMultiplierRatio H θ)
        (rationalAffineOffsetRatio A H θ+rationalAffineMultiplierRatio H θ))^2 < q := by
  have hcA : ContinuousAt (fun θ : ℝ => rationalAffineOffsetRatio A H θ) 0 := by
    exact (continuousAt_const.max
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).div
        (continuousAt_const.sub continuousAt_id) (by norm_num)
  have hcH : ContinuousAt (fun θ : ℝ => rationalAffineMultiplierRatio H θ) 0 := by
    exact (continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (by norm_num)
  have hc : ContinuousAt (fun θ : ℝ =>
      (c*max (1+2*rationalAffineMultiplierRatio H θ)
        (rationalAffineOffsetRatio A H θ+rationalAffineMultiplierRatio H θ))^2) 0 :=
    (continuousAt_const.mul ((continuousAt_const.add (continuousAt_const.mul hcH)).max
      (hcA.add hcH))).pow 2
  have he : ∀ᶠ θ : ℝ in nhds 0,
      (c*max (1+2*rationalAffineMultiplierRatio H θ)
        (rationalAffineOffsetRatio A H θ+rationalAffineMultiplierRatio H θ))^2 < q := by
    apply hc.eventually_lt continuousAt_const
    simpa only [rationalAffine_sharp_max_zero] using hq
  obtain ⟨r, hr, hrall⟩ := Metric.eventually_nhds_iff.mp he
  let θ : ℝ := min r (1/4) / 2
  have hm : 0< min r (1/4 : ℝ) := lt_min hr (by norm_num)
  have hθ : 0<θ := by dsimp [θ]; positivity
  have hθr : θ< r := by
    have h := min_le_left r (1/4 : ℝ)
    dsimp [θ]
    linarith
  have hθquarter : θ<1/4 := by
    have h := min_le_right r (1/4 : ℝ)
    dsimp [θ]
    linarith
  refine ⟨θ,hθ,hθquarter,hrall ?_⟩
  simpa only [Real.dist_eq, sub_zero, abs_of_pos hθ] using hθr

/-- The transformed degree ratios are nonnegative for nonnegative initial ratios. -/
theorem rationalAffine_ratios_nonneg {A H θ : ℝ} (hA : 0≤ A) (hH : 0≤ H)
    (hθ : 0≤θ) (hθ1 : θ<1) :
    0≤ rationalAffineOffsetRatio A H θ ∧ 0≤ rationalAffineMultiplierRatio H θ := by
  have hd : 0<1-θ := sub_pos.mpr hθ1
  exact ⟨div_nonneg (hA.trans (le_max_left _ _)) hd.le,
    div_nonneg (add_nonneg hH hθ) hd.le⟩

/-- Real degree inequalities for the residue transformation and the shortened interval. -/
theorem rationalAffine_transformed_degree_bounds {A H θ d t e da dM : ℝ}
    (hA : 0≤ A) (hH : 0≤ H) (hθ : 0≤θ) (hθ1 : θ<1) (hd : 0≤ d)
    (ht : t≤θ*d) (he : e≤θ*d) (ha : da≤ A*d) (hM : dM≤ H*d) :
    max da (t+e+dM) ≤ rationalAffineOffsetRatio A H θ*(d-t) ∧
      dM+t ≤ rationalAffineMultiplierRatio H θ*(d-t) := by
  have hden : 0<1-θ := sub_pos.mpr hθ1
  have hlow : (1-θ)*d≤ d-t := by nlinarith
  obtain ⟨hAr,hHr⟩ := rationalAffine_ratios_nonneg hA hH hθ hθ1
  constructor
  · calc
      max da (t+e+dM) ≤ max A (H+2*θ)*d := by
        apply max_le
        · exact ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
        · have htop := mul_le_mul_of_nonneg_right (le_max_right A (H+2*θ)) hd
          nlinarith
      _ = rationalAffineOffsetRatio A H θ*((1-θ)*d) := by
        dsimp only [rationalAffineOffsetRatio]
        rw [← mul_assoc, div_mul_cancel₀ _ hden.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hAr
  · calc
      dM+t ≤ (H+θ)*d := by nlinarith
      _ = rationalAffineMultiplierRatio H θ*((1-θ)*d) := by
        dsimp only [rationalAffineMultiplierRatio]
        rw [← mul_assoc, div_mul_cancel₀ _ hden.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hHr

/-- Natural degree specialization, with the exact truncated subtraction `d-t`. -/
theorem rationalAffine_transformed_natDegree_bounds {A H θ : ℝ}
    (hA : 0≤ A) (hH : 0≤ H) (hθ : 0≤θ) (hθ1 : θ<1)
    (d t e da dM : ℕ) (ht : (t : ℝ)≤θ*d) (he : (e : ℝ)≤θ*d)
    (ha : (da : ℝ)≤ A*d) (hM : (dM : ℝ)≤ H*d) :
    ((max da (t+e+dM) : ℕ) : ℝ) ≤ rationalAffineOffsetRatio A H θ*(d-t : ℕ) ∧
      ((dM+t : ℕ) : ℝ) ≤ rationalAffineMultiplierRatio H θ*(d-t : ℕ) := by
  have htd : t≤ d := by
    have hcast : (t : ℝ)≤ d := ht.trans
      ((mul_le_mul_of_nonneg_right hθ1.le (Nat.cast_nonneg d)).trans_eq (one_mul _))
    exact_mod_cast hcast
  simpa only [Nat.cast_max, Nat.cast_add, Nat.cast_sub htd] using
    rationalAffine_transformed_degree_bounds hA hH hθ hθ1 (Nat.cast_nonneg d) ht he ha hM

/-- The original degree gap survives when the residue and shift degrees total less than `d`. -/
theorem rationalAffine_transformed_degree_gap {d t e da dM : ℕ}
    (hgap : da ≠ d+dM) (hte : t+e< d) :
    max da (t+e+dM) ≠ (d-t)+(dM+t) := by omega

/-- Exact exponent accounting for the number of residue classes. -/
theorem rationalAffine_residue_rpow_eq {q : ℝ} (hq : 0< q) (C δ d t : ℝ) :
    q^t*C*q^((1-δ)*(d-t)) = C*q^(d-δ*(d-t)) := by
  calc
    _ = C*(q^t*q^((1-δ)*(d-t))) := by ring
    _ = C*q^(t+(1-δ)*(d-t)) := by rw [← Real.rpow_add hq]
    _ = _ := by congr 2; ring

/-- A residue count costs only the proportional interval loss in the saving exponent. -/
theorem rationalAffine_residue_rpow_bound {q C δ θ d t : ℝ}
    (hq : 1≤ q) (hC : 0≤ C) (hδ : 0≤δ) (ht : t≤θ*d) :
    q^t*C*q^((1-δ)*(d-t)) ≤ C*q^((1-δ*(1-θ))*d) := by
  rw [rationalAffine_residue_rpow_eq (zero_lt_one.trans_le hq)]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow_of_exponent_le hq
  have h := mul_le_mul_of_nonneg_left ht hδ
  nlinarith

/-- Natural interval lengths satisfy the same residue-count estimate. -/
theorem rationalAffine_residue_count_bound {q C δ θ : ℝ}
    (hq : 1≤ q) (hC : 0≤ C) (hδ : 0≤δ) (d t : ℕ) (htd : t≤ d)
    (ht : (t : ℝ)≤θ*d) :
    q^t*C*q^((1-δ)*((d-t : ℕ) : ℝ)) ≤ C*q^((1-δ*(1-θ))*(d : ℝ)) := by
  rw [← Real.rpow_natCast q t, Nat.cast_sub htd]
  exact rationalAffine_residue_rpow_bound hq hC hδ ht

/-- A proportional lower bound for the removed interval gives a fixed saving on bad residues. -/
theorem rationalAffine_bad_residue_bound {q K θ : ℝ}
    (hq : 1≤ q) (hK : 0≤ K) (d t : ℕ) (htd : t≤ d)
    (ht : θ*(d : ℝ)/4≤ t) :
    K*q^(d-t) ≤ K*q^((1-θ/4)*(d : ℝ)) := by
  rw [← Real.rpow_natCast q (d-t), Nat.cast_sub htd]
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le hq
  nlinarith

/-- Both residue contributions retain a positive common saving. -/
theorem rationalAffine_combined_saving_pos {δ θ : ℝ} (hδ : 0<δ)
    (hθ : 0<θ) (hθ1 : θ<1) : 0< min (δ*(1-θ)) (θ/4) :=
  lt_min (mul_pos hδ (sub_pos.mpr hθ1)) (div_pos hθ (by norm_num))

end ChowlaAndTwinPrimeOverFqT
