module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GlobalMomentReduction

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ConductorThresholdMoment
open Complex Real MeasureTheory GlobalMomentReduction

/-- The bounded-conductor part of the actual weighted sixth moment is elementary. -/
theorem bounded_conductor {Q η : ℝ} (hQ : 1≤Q) (hη : 0≤η)
    {q : ℕ} [NeZero q] (hq : (q:ℝ)≤Q) (χ : DirichletCharacter ℂ q) (hχ : χ≠1)
    {T : ℝ} (hT : 1≤T) :
    (∫ u in -T..T, weightedSixth q χ u) ≤ (2*14^6*Q^5)*(q:ℝ)^(1+η)*T^7 := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hqp : (q:ℝ)≤(q:ℝ)^(1+η) := by
    nth_rw 1 [← Real.rpow_one (q:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  apply (crude_global_moment χ hχ hT).trans
  calc
    _ = (2*14^6)*(q:ℝ)^5*(q:ℝ)*T^7 := by ring
    _ ≤ (2*14^6)*Q^5*(q:ℝ)^(1+η)*T^7 := by gcongr
    _ = _ := by ring

/-- A conductor threshold may depend on the loss parameter; it is chosen before q and chi. -/
def LowHeightAboveThreshold : Prop :=
  ∃ B : ℝ, 2<B ∧ ∀ η : ℝ, 0<η → ∃ Q A : ℝ, 0≤A ∧
    ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → Q≤(q:ℝ) → ∀ T : ℝ, 1≤T → T≤(q:ℝ)^(1/13:ℝ) →
      (∫ u in -T..T, weightedSixth q χ u)≤A*(q:ℝ)^(1+η)*T^B

/-- The exact low-height root input follows from its large-conductor form without losing conductor powers. -/
theorem lowHeight_of_above (h : LowHeightAboveThreshold) : LowHeightGlobalMomentBound := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨max B 7,hB.trans_le (le_max_left _ _),?_⟩
  intro η hη
  obtain ⟨Q,A,hA,ha⟩ := h η hη
  let D : ℝ := 2*14^6*(max 1 Q)^5
  have hD : 0≤D := by dsimp [D];positivity
  refine ⟨max A D,hA.trans (le_max_left _ _),?_⟩
  intro q hq _ χ hχp hχ T hT hlow
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  by_cases hlarge : Q≤(q:ℝ)
  · apply (ha q hq χ hχp hχ hlarge T hT hlow).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hT (le_max_left _ _)) (by positivity) (by positivity)
  · have hh := bounded_conductor (Q := max 1 Q) (le_max_left _ _) hη.le
      ((le_of_lt (lt_of_not_ge hlarge)).trans (le_max_right _ _)) χ hχ hT
    apply hh.trans
    change D*(q:ℝ)^(1+η)*T^7≤_
    have hTp : T^7≤T^(max B 7) := by
      rw [← Real.rpow_natCast T 7]
      exact Real.rpow_le_rpow_of_exponent_le hT (le_max_right _ _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      hTp (by positivity) (by positivity)

end DirichletWeylBound.ConductorThresholdMoment
