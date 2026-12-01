module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalRapidFamilyBudget

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalRightSpectrum
open Complex Real MeasureTheory ProductMellin AnisotropicHMellin HOctantPoisson

/-- On the original right line the actual spectrum error needs only unweighted L1 mass. -/
theorem exists_bound (c ε : ℝ) (hc : 0<c) (hε : 0<ε) :
    ∃K : ℝ,0<K ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀R : Space→ℂ,
      Integrable (fun t=>‖R t‖) →
      ‖AnisotropicPrincipalProfile.error χ R (fun _=>1+c)‖≤K*(q:ℝ)^ε*(∫t : Space,‖R t‖) := by
  obtain ⟨D,hD,hd⟩ := DualAllPrimes.exists_principal_bound (1+c) ε (by linarith) hε
  refine ⟨D/(2*π)^4,by positivity,?_⟩
  intro q _ hq χ hχ R hi
  have hp (t : Space) : ‖R t*DualAllPrimes.principal χ (verticalLine (fun _=>1+c) t)‖≤D*(q:ℝ)^ε*‖R t‖ := by
    rw [norm_mul]
    have hb := hd q hq χ hχ (verticalLine (fun _=>1+c) t) (fun i=>by simp [verticalLine])
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_comm ..)
  have hn : ‖∫t : Space,R t*DualAllPrimes.principal χ (verticalLine (fun _=>1+c) t)‖≤D*(q:ℝ)^ε*(∫t : Space,‖R t‖) := by
    calc
      _ ≤ ∫t : Space,D*(q:ℝ)^ε*‖R t‖ := norm_integral_le_of_norm_le (hi.const_mul _) (Filter.Eventually.of_forall hp)
      _ = _ := integral_const_mul _ _
  calc
    _ = ((2*π)^4)⁻¹*‖∫t : Space,R t*DualAllPrimes.principal χ (verticalLine (fun _=>1+c) t)‖ := by
      simp only [AnisotropicPrincipalProfile.error,norm_mul,norm_inv,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    _ ≤ ((2*π)^4)⁻¹*(D*(q:ℝ)^ε*(∫t : Space,‖R t‖)) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

/-- Arbitrary retained subsets preserve the genuine rapid spectrum-error budget. -/
theorem exists_family_bound (η c : ℝ) (hη : 0<η) (hc : 0<c) :
    ∃K : ℝ,0<K ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T : ℝ,1≤T → 2≤(q:ℝ)*T →
      ∀S : Finset DyadicTailSummation.Index,S⊆AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
      ∀R : DyadicTailSummation.Index→Signs→Space→ℂ,
      (∀v∈S,∀e,Integrable (fun t=>‖R v e t‖)) → ∀B : ℝ,0≤B →
      (∀v∈S,∀e,(∫t : Space,‖R v e t‖)≤B*‖AdmissibleShortHFullFamily.coefficient q v‖*T*((q:ℝ)*T)^(-(1:ℝ))) →
      ‖∑v∈S,∑e : Signs,AnisotropicPrincipalProfile.error χ (R v e) (fun _=>1+c)‖≤
        K*B*(q:ℝ)^η*T^(1+η) := by
  classical
  obtain ⟨D,hD,hd⟩ := exists_bound c (1/4) hc (by norm_num)
  obtain ⟨J,hJ,hj⟩ := PrincipalRapidFamilyBudget.exists_bound η hη
  refine ⟨D*J,by positivity,?_⟩
  intro q _ hq χ hχ T hT hQ S hS R hi B hB hmass
  let A : DyadicTailSummation.Index→Signs→ℝ := fun v _=>
    B*‖AdmissibleShortHFullFamily.coefficient q v‖*T*((q:ℝ)*T)^(-(1:ℝ))
  have hA (v) (e : Signs) : 0≤A v e := by dsimp [A];positivity
  have hsum : (∑v∈S,∑e : Signs,∫t : Space,‖R v e t‖)≤
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,A v e := by
    apply (Finset.sum_le_sum (fun v hv=>Finset.sum_le_sum (fun e _=>hmass v hv e))).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg hS (by intros;exact Finset.sum_nonneg (fun e _=>hA _ e))
  have hbudget := hj q T hT hQ (1/4) (by norm_num) B hB A (by intros;exact le_rfl)
  calc
    _ ≤ ∑v∈S,∑e : Signs,‖AnisotropicPrincipalProfile.error χ (R v e) (fun _=>1+c)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _=>norm_sum_le _ _))
    _ ≤ ∑v∈S,∑e : Signs,D*(q:ℝ)^(1/4:ℝ)*(∫t : Space,‖R v e t‖) :=
      Finset.sum_le_sum (fun v hv=>Finset.sum_le_sum (fun e _=>hd q hq χ hχ _ (hi v hv e)))
    _ = D*((q:ℝ)^(1/4:ℝ)*(∑v∈S,∑e : Signs,∫t : Space,‖R v e t‖)) := by simp only [Finset.mul_sum,mul_assoc]
    _ ≤ D*((q:ℝ)^(1/4:ℝ)*(∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,A v e)) := by gcongr
    _ ≤ D*(J*B*(q:ℝ)^η*T^(1+η)) := mul_le_mul_of_nonneg_left hbudget hD.le
    _ = _ := by ring

end DirichletWeylBound.PrincipalRightSpectrum
