module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortOuterMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalRapidFamilyBudget
open Real HOctantPoisson

/-- A single inverse conductor-height power absorbs every principal conductor exponent at most one,
while the literal harmonic d and dyadic family cost only an arbitrarily small power. -/
theorem exists_bound (η : ℝ) (hη : 0<η) :
    ∃K : ℝ,0<K ∧ ∀(q : ℕ) [NeZero q],∀T : ℝ,1≤T → 2≤(q:ℝ)*T →
      ∀κ : ℝ,κ≤1 → ∀B : ℝ,0≤B → ∀A : DyadicTailSummation.Index→Signs→ℝ,
      (∀v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∀e,
        A v e≤B*‖AdmissibleShortHFullFamily.coefficient q v‖*T*((q:ℝ)*T)^(-(1:ℝ))) →
      (q:ℝ)^κ*(∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,A v e)≤
        K*B*(q:ℝ)^η*T^(1+η) := by
  classical
  obtain ⟨D,hD,hd⟩ := AdmissibleShortOuterMass.exists_weighted_bound η hη
  refine ⟨(Fintype.card Signs:ℝ)*D,by positivity,?_⟩
  intro q inst T hT hQ κ hκ B hB A hA
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hq0 : (0:ℝ)<q := by positivity
  have hT0 : 0<T := by linarith
  have hQ0 : 0<(q:ℝ)*T := by positivity
  have hsave : (q:ℝ)^κ*((q:ℝ)*T)^(-(1:ℝ))≤1 := by
    have hp : (q:ℝ)^κ≤(q:ℝ)*T := by
      calc
        _ ≤ (q:ℝ)^1 := Real.rpow_le_rpow_of_exponent_le hq hκ
        _ = (q:ℝ) := Real.rpow_one _
        _ ≤ _ := by nlinarith
    rw [Real.rpow_neg_one,←div_eq_mul_inv]
    exact (div_le_one hQ0).mpr hp
  have hpoint (v) (hv : v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T)) (e : Signs) :
      (q:ℝ)^κ*A v e≤B*‖AdmissibleShortHFullFamily.coefficient q v‖*T := by
    calc
      _ ≤ (q:ℝ)^κ*(B*‖AdmissibleShortHFullFamily.coefficient q v‖*T*((q:ℝ)*T)^(-(1:ℝ))) :=
        mul_le_mul_of_nonneg_left (hA v hv e) (by positivity)
      _ = (B*‖AdmissibleShortHFullFamily.coefficient q v‖*T)*((q:ℝ)^κ*((q:ℝ)*T)^(-(1:ℝ))) := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsave (by positivity : 0≤B*‖AdmissibleShortHFullFamily.coefficient q v‖*T)
  calc
    _ = ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,(q:ℝ)^κ*A v e := by simp only [Finset.mul_sum]
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,B*‖AdmissibleShortHFullFamily.coefficient q v‖*T :=
      Finset.sum_le_sum (fun v hv=>Finset.sum_le_sum (fun e _=>hpoint v hv e))
    _ = (Fintype.card Signs:ℝ)*B*T*(∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),‖AdmissibleShortHFullFamily.coefficient q v‖) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring
    _ ≤ (Fintype.card Signs:ℝ)*B*T*(D*((q:ℝ)*T)^η) := mul_le_mul_of_nonneg_left (hd q ((q:ℝ)*T) hQ) (by positivity)
    _ = _ := by rw [Real.mul_rpow hq0.le hT0.le,Real.rpow_add hT0,Real.rpow_one];ring

end DirichletWeylBound.PrincipalRapidFamilyBudget
