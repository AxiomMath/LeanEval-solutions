module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaKernelDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCuspJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaCuspLaplacian
open UpperHalfPlane Complex Matrix
open TernaryThetaCosetKernel TernaryThetaDiscriminant TernaryThetaCosetTauRegularity
open TernaryThetaCosetTauDifferential TernaryThetaKernelDifferential
open scoped MatrixGroups

lemma cusp_bound (N : ℕ) [NeZero N] (r : Residues N) (σ : SL(2,ℤ)) (τ : ℍ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, |z.re| ≤ 1/2 → 1 ≤ z.im →
      ‖CompactQuotientGreen.Delta (fun w => normalized N r w τ) (σ • z)‖ ≤ C*z.im^6 := by
  obtain ⟨A,hA,h20⟩ := TernaryThetaCuspJets.sumJet_bound N r σ τ.im_pos 2 0
  obtain ⟨B,hB,h02⟩ := TernaryThetaCuspJets.sumJet_bound N r σ τ.im_pos 0 2
  obtain ⟨C,hC,h10⟩ := TernaryThetaCuspJets.sumJet_bound N r σ τ.im_pos 1 0
  obtain ⟨D,hD,h01⟩ := TernaryThetaCuspJets.sumJet_bound N r σ τ.im_pos 0 1
  refine ⟨4*Real.sqrt τ.im*(τ.im^2*(A+B)+τ.im/2*C+3*τ.im/2*D),by positivity,?_⟩
  intro z hx hy
  let F := PlaneJetSeries.sumJet (jet N r (σ • z))
  have hτ : weightedDelta (1/2) (fun t => normalized N r (σ • z) t) τ =
      TernaryThetaSummandDifferential.weightLap (1/2) (normalizedJet F) τ.re τ.im :=
    weightedDelta_eq _ _ _ (fun t => (normalizedJet_eq_normalized N r (σ • z) t).symm) τ
  rw [intertwining,hτ,weight_formula F (sumJet_derivatives N r (σ • z)) τ.re τ.im τ.im_pos]
  have hnorm : ‖-(τ.im : ℂ)^2*(F 2 0 (τ.re,τ.im)+F 0 2 (τ.re,τ.im)) +
      Complex.I*(τ.im : ℂ)/2*F 1 0 (τ.re,τ.im)-3*(τ.im : ℂ)/2*F 0 1 (τ.re,τ.im)‖ ≤
      τ.im^2*(‖F 2 0 (τ.re,τ.im)‖+‖F 0 2 (τ.re,τ.im)‖)+
        τ.im/2*‖F 1 0 (τ.re,τ.im)‖+3*τ.im/2*‖F 0 1 (τ.re,τ.im)‖ := by
    calc
      _ ≤ ‖-(τ.im : ℂ)^2*(F 2 0 (τ.re,τ.im)+F 0 2 (τ.re,τ.im))‖+
          ‖Complex.I*(τ.im : ℂ)/2*F 1 0 (τ.re,τ.im)‖+
          ‖3*(τ.im : ℂ)/2*F 0 1 (τ.re,τ.im)‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ = τ.im^2*‖F 2 0 (τ.re,τ.im)+F 0 2 (τ.re,τ.im)‖+
          τ.im/2*‖F 1 0 (τ.re,τ.im)‖+3*τ.im/2*‖F 0 1 (τ.re,τ.im)‖ := by
        simp only [norm_mul,norm_neg,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos τ.im_pos,Complex.norm_I,norm_ofNat,one_mul]
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have hh : ‖-(τ.im : ℂ)^2*(F 2 0 (τ.re,τ.im)+F 0 2 (τ.re,τ.im)) +
      Complex.I*(τ.im : ℂ)/2*F 1 0 (τ.re,τ.im)-3*(τ.im : ℂ)/2*F 0 1 (τ.re,τ.im)‖ ≤
      (τ.im^2*(A+B)+τ.im/2*C+3*τ.im/2*D)*z.im^6 := by
    apply hnorm.trans
    calc
      _ ≤ τ.im^2*(A*z.im^6+B*z.im^6)+τ.im/2*(C*z.im^6)+3*τ.im/2*(D*z.im^6) := by
        gcongr
        · exact h20 z hx hy (τ.re,τ.im) le_rfl
        · exact h02 z hx hy (τ.re,τ.im) le_rfl
        · exact h10 z hx hy (τ.re,τ.im) le_rfl
        · exact h01 z hx hy (τ.re,τ.im) le_rfl
      _ = _ := by ring
  simp only [norm_mul,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ 4*(Real.sqrt τ.im*((τ.im^2*(A+B)+τ.im/2*C+3*τ.im/2*D)*z.im^6)) := by gcongr
    _ = _ := by ring

end DirichletWeylBound.TernaryThetaCuspLaplacian
