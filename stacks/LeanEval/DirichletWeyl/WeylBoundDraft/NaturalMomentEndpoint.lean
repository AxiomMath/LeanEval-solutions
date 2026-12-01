module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalMomentComparison
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeOrientedEndpoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalMomentEndpoint
open Complex MeasureTheory NaturalMomentComparison

/-- Honest LOW natural-test producer. The conductor loss q is absent here. -/
def LowTestBound : Prop :=
  ∃ B : ℝ,0<B ∧ ∀ η : ℝ,0<η → ∃ Q A : ℝ,0≤A ∧
    ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → Q≤(q:ℝ) → ∀ T : ℝ,1≤T → T≤(q:ℝ)^(1/13:ℝ) →
      Integrable (fun t : ℝ => (SpectralTest.lowTest T (t:ℂ)).re*FrickeOrientedMoment.naturalSixth χ t) ∧
      moment χ (fun t => (SpectralTest.lowTest T (t:ℂ)).re)≤A*(q:ℝ)^η*T^B

/-- Honest actual NEWshort producer with the exact admissible width and conductor normalization. -/
def ShortTestBound : Prop :=
  ∀ η : ℝ,0<η → ∀ δ : ℝ,0<δ →
    ∃ ε₀ : ℝ,0<ε₀ ∧ ε₀≤1/2 ∧ ∃ A : ℝ,0≤A ∧ ∃ K : ℝ,1≤K ∧
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ≠1 → ∀ T : ℝ,K*(q:ℝ)^δ≤T →
        Integrable (fun t : ℝ => (AdmissibleShortTest.test T (T^ε₀) (t:ℂ)).re*
          FrickeOrientedMoment.naturalSixth χ t) ∧
        moment χ (fun t => (AdmissibleShortTest.test T (T^ε₀) (t:ℂ)).re)≤
          A*(q:ℝ)^η*T^(1+η)

/-- The LOW tested moment gives the already verified oriented interval producer. -/
theorem low_oriented (h : LowTestBound) : FrickeOrientedEndpoint.LowAboveThreshold := by
  obtain ⟨B,hB,h⟩:=h
  refine ⟨B+2,by linarith,?_⟩
  intro η hη
  obtain ⟨Q,A,hA,h⟩:=h η hη
  refine ⟨Q,(4/Real.exp (-1))*A,by positivity,?_⟩
  intro q hq inst χ hprim hχ hQ T hT hlow
  obtain ⟨hi,hh⟩:=h q hq χ hprim hχ hQ T hT hlow
  have hT0 : 0<T := by linarith
  have hc : 0<Real.exp (-1)/(4*T^2) := by positivity
  apply (interval_le_moment χ _ (SpectralTest.lowTest_real_nonneg T) hi (-T) T
    (Real.exp (-1)/(4*T^2)) (by linarith) hc
    (fun _ ht=>SpectralTest.lowTest_lower hT (abs_le.mpr ht))).trans
  calc
    _ ≤ (A*(q:ℝ)^η*T^B)/(Real.exp (-1)/(4*T^2)) := div_le_div_of_nonneg_right hh hc.le
    _ = _ := by
      rw [Real.rpow_add hT0,Real.rpow_two]
      field_simp

/-- The NEWshort tested moment gives the already verified oriented unit-interval producer. -/
theorem short_oriented (h : ShortTestBound) : FrickeOrientedEndpoint.ShortBound := by
  intro η hη δ hδ
  obtain ⟨ε₀,hε,hhalf,A,hA,K,hK,h⟩:=h η hη δ hδ
  refine ⟨Real.cosh 1*A,by positivity,K,hK,?_⟩
  intro q hq inst χ hprim hχ T hT
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT1 : 1≤T := by have hp:=Real.one_le_rpow hq1 hδ.le; nlinarith
  have hΔ : 1≤T^ε₀:=Real.one_le_rpow hT1 hε.le
  obtain ⟨hi,hh⟩:=h q hq χ hprim hχ T hT
  have hc : 0<1/Real.cosh 1 := by positivity
  apply (interval_le_moment χ _ (fun t=>(AdmissibleShortTest.real_pos T (T^ε₀) t).le) hi
    T (T+1) (1/Real.cosh 1) (by linarith) hc
    (fun t ht=>AdmissibleShortTest.lower hΔ (by linarith) ht)).trans
  calc
    _ ≤ (A*(q:ℝ)^η*T^(1+η))/(1/Real.cosh 1) := div_le_div_of_nonneg_right hh hc.le
    _ = _ := by field_simp

/-- Exact first root obligation, using the proved inverse-character family transfer. -/
theorem low_root (h : LowTestBound) : ConductorThresholdMoment.LowHeightAboveThreshold :=
  FrickeOrientedEndpoint.low_of_oriented (low_oriented h)

/-- Exact second root obligation, using the proved inverse-character family transfer. -/
theorem short_root (h : ShortTestBound) : WeightedShortMomentBound :=
  FrickeOrientedEndpoint.short_of_oriented (short_oriented h)

end DirichletWeylBound.NaturalMomentEndpoint
