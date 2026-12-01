module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFEDiagonalBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedShortAFEDiagonalEndpoint
open Complex MeasureTheory Set WeightedShortAFEDiagonalBound

/-- The genuine NEWshort diagonal moment is integrable for every admissible parameter pair. -/
lemma integrable_moment (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Integrable (fun t:ℝ=>‖AdmissibleShortTest.test T Δ (t:ℂ)‖*|t| *DiagonalWeightSum.diagonalSum χ t) := by
  obtain ⟨A,hA,hb⟩ := AdmissibleShortDiagonalMoment.exists_bound 1 zero_lt_one le_rfl
  exact (hb q χ T Δ hΔ (by nlinarith)).1

lemma summable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Summable (fun p:EisensteinAFE.CubicIndex q=>‖term T Δ χ p‖) :=
  summable_norm T Δ hΔ hT χ (integrable_moment T Δ hΔ hT χ)

/-- Actual factor-four diagonal exchange with no integrability premise left to discharge. -/
lemma integral_identity (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑'p:EisensteinAFE.CubicIndex q,term T Δ χ p)=
      (4/Real.pi^2:ℂ)*(∫t:ℝ in Ioi 0,∑'p:CubicAFECollision.Index q,
        (WeightedShortAFEGeometry.twist χ (CubicAFECollision.lift p)/(CubicAFEIndex.denominator (CubicAFECollision.lift p):ℂ))*
          WeightedShortAFEDiagonalSpectral.kernel T Δ χ (CubicAFECollision.lift p) t) :=
  integral_identity_four T Δ hΔ hT χ (integrable_moment T Δ hΔ hT χ)

/-- One conductor-uniform constant works for every sufficiently small positive width exponent. -/
theorem exists_uniform_width_bound (η : ℝ) (hη : 0<η) :
    ∃εmax : ℝ,0<εmax ∧ εmax≤1/2 ∧ ∃C : ℝ,0<C ∧
      ∀ε₀ : ℝ,0<ε₀ → ε₀≤εmax → ∀(q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (T : ℝ),1≤T →
      Summable (fun p:EisensteinAFE.CubicIndex q => ‖term T (T^ε₀) χ p‖) ∧
      (∑'p:EisensteinAFE.CubicIndex q,‖term T (T^ε₀) χ p‖)≤C*(q:ℝ)^η*T^(1+η) := by
  let θ : ℝ := min (η/4) (1/4)
  have hθ : 0<θ := lt_min (by positivity) (by norm_num)
  have hθ4 : θ≤1/4 := min_le_right _ _
  have hθη : θ≤η := (min_le_left _ _).trans (by linarith)
  have hθ2 : 2*θ≤η := by have h:=min_le_left (η/4) (1/4);dsimp [θ];linarith
  obtain ⟨A,hA,hb⟩ := AdmissibleShortDiagonalMoment.exists_bound θ hθ (by linarith)
  refine ⟨θ,hθ,by linarith,(4/Real.pi^2)*A,by positivity,?_⟩
  intro ε₀ hε hεθ q inst χ T hT
  have hT0 : 0<T := zero_lt_one.trans_le hT
  have hΔ : 1≤T^ε₀ := Real.one_le_rpow hT hε.le
  have hDT : T^ε₀≤T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT (show ε₀≤1 by linarith)
  have hD2 : (T^ε₀)^2≤T := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hT0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hT (show ε₀*(2:ℝ)≤1 by linarith)).trans_eq (Real.rpow_one T)
  obtain ⟨hM,hMb⟩ := hb q χ T (T^ε₀) hΔ hDT
  refine ⟨summable_norm T (T^ε₀) hΔ hD2 χ hM,?_⟩
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le (n:=q)
  have hqp := Real.rpow_le_rpow_of_exponent_le hq hθη
  have hTp : T^(ε₀+(1+θ))≤T^(1+η) :=
    Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  calc
    _ ≤ (4/Real.pi^2)*AdmissibleShortDiagonalMoment.moment χ T (T^ε₀) :=
      tsum_norm_le T (T^ε₀) hΔ hD2 χ hM
    _ ≤ (4/Real.pi^2)*(A*(q:ℝ)^θ*T^ε₀*T^(1+θ)) :=
      mul_le_mul_of_nonneg_left hMb (by positivity)
    _ = ((4/Real.pi^2)*A)*(q:ℝ)^θ*T^(ε₀+(1+θ)) := by rw [Real.rpow_add hT0 ε₀ (1+θ)];ring
    _ ≤ _ := by gcongr

/-- Exact requested NEWshort collision-diagonal estimate with width chosen before q,χ,T. -/
theorem exists_bound (η : ℝ) (hη : 0<η) :
    ∃ε₀ : ℝ,0<ε₀ ∧ ε₀≤1/2 ∧ ∃C : ℝ,0<C ∧
      ∀(q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),1≤T →
      Summable (fun p:EisensteinAFE.CubicIndex q => ‖term T (T^ε₀) χ p‖) ∧
      (∑'p:EisensteinAFE.CubicIndex q,‖term T (T^ε₀) χ p‖)≤C*(q:ℝ)^η*T^(1+η) := by
  obtain ⟨ε₀,hε,hε2,C,hC,hb⟩ := exists_uniform_width_bound η hη
  exact ⟨ε₀,hε,hε2,C,hC,hb ε₀ hε le_rfl⟩

/-- The norm of the literal diagonal sum obeys the same conductor and height scale. -/
theorem exists_sum_bound (η : ℝ) (hη : 0<η) :
    ∃ε₀ : ℝ,0<ε₀ ∧ ε₀≤1/2 ∧ ∃C : ℝ,0<C ∧
      ∀(q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),1≤T →
      ‖∑'p:EisensteinAFE.CubicIndex q,term T (T^ε₀) χ p‖≤C*(q:ℝ)^η*T^(1+η) := by
  obtain ⟨ε₀,hε,hε2,C,hC,hb⟩ := exists_bound η hη
  refine ⟨ε₀,hε,hε2,C,hC,?_⟩
  intro q inst χ T hT
  obtain ⟨hs,h⟩ := hb q χ T hT
  exact (norm_tsum_le_tsum_norm hs).trans h

end DirichletWeylBound.WeightedShortAFEDiagonalEndpoint
