module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularTauJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfComponentIntegrability
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaHalfJetEnvelope
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorKernel
open TernaryThetaRectangularTauJets TernaryThetaMajorant TernaryThetaPartialDerivatives
open TernaryThetaSelectedDilation

lemma continuous_coefficient (odd : Bool) (w : Fin 3 → ℝ) :
    Continuous (fun z : ℍ => coefficient odd z w) := by
  cases odd
  · exact continuous_const
  · exact Complex.continuous_ofReal.comp (TernaryThetaOddVectorRegularity.continuous_negative w)

lemma measurable_jet (odd : Bool) (M R : ℕ) (r : Residues M R)
    (w : Fin 3 → ℤ) (j k : ℕ) (p : ℝ × ℝ) :
    Measurable (fun z : ℍ => jet odd M R r (halfSource z) w j k p) := by
  have hR : Continuous (fun z : ℍ => majorant z (point M R r w)) :=
    TernaryThetaCoercivity.continuous_majorant.comp
      (f := fun z : ℍ => (z,point M R r w)) (continuous_id.prodMk continuous_const)
  have hv : Continuous (fun z : ℍ => vFactor z (point M R r w)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul hR)
  have h : Continuous (fun z : ℍ => jet odd M R r z w j k p) :=
    (continuous_coefficient odd _).mul (((hv.pow k).mul continuous_const).mul
      ((continuous_const.add (hv.mul continuous_const)).cexp))
  exact (h.comp TernaryThetaHalfCuspCoercivity.continuous_halfSource).measurable

lemma measurable_sumJet (odd : Bool) (M R : ℕ) (r : Residues M R)
    (j k : ℕ) (p : ℝ × ℝ) :
    Measurable (fun z : ℍ => PlaneJetSeries.sumJet (jet odd M R r (halfSource z)) j k p) :=
  Measurable.tsum (fun w => measurable_jet odd M R r w j k p)

lemma even_term_pure (M R : ℕ) (r : Residues M R) (z τ : ℍ)
    (hτ : τ.re = 0) (w : Fin 3 → ℤ) :
    TernaryThetaRectangularEvenKernel.term M R r z τ w =
      (‖TernaryThetaRectangularEvenKernel.term M R r z τ w‖ : ℂ) := by
  rw [TernaryThetaRectangularEvenRegularity.norm_term,
    TernaryThetaRectangularEvenKernel.term, TernaryThetaSchwartz.gaussian_apply]
  unfold scalarTerm
  rw [hτ,Complex.ofReal_zero,mul_zero,zero_add]
  rw [vFactor,←Complex.ofReal_mul,←Complex.ofReal_exp]
  congr 2
  ring

lemma norm_even_raw_pure (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R)
    (z τ : ℍ) (hτ : τ.re = 0) :
    (∑' w, ‖TernaryThetaRectangularEvenKernel.term M R r z τ w‖) =
      ‖TernaryThetaRectangularEvenKernel.raw M R r z τ‖ := by
  have he : TernaryThetaRectangularEvenKernel.raw M R r z τ =
      ((∑' w, ‖TernaryThetaRectangularEvenKernel.term M R r z τ w‖ : ℝ) : ℂ) := by
    calc
      _ = ∑' w, (‖TernaryThetaRectangularEvenKernel.term M R r z τ w‖ : ℂ) :=
        tsum_congr (even_term_pure M R r z τ hτ)
      _ = _ := (Complex.ofRealCLM.map_tsum
        (TernaryThetaRectangularEvenKernel.summable M R r z τ).norm).symm
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]

/-- Original-source-uniform domination of every rectangular even or odd target jet.
No relation between the original domain level and the rectangular lattice parameters is required. -/
lemma sumJet_bound (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R)
    {δ : ℝ} (hδ : 0 < δ) (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ τ : ℍ, ∀ z : ℍ, ∀ p : ℝ × ℝ, δ ≤ p.2 →
      ‖PlaneJetSeries.sumJet (jet odd M R r (halfSource z)) j k p‖ ≤
        C * ‖TernaryThetaHalfComponentIntegrability.evenKernel M R r z τ‖ := by
  obtain ⟨D,hD,τ,hτ,hb⟩ := pointwise_bound odd M R r hδ j k
  have hsqrt : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr τ.im_pos
  refine ⟨D/Real.sqrt τ.im,by positivity,τ,?_⟩
  intro z p hp
  have hs := PlaneJetSeries.summable_norm (bandBounds odd M R r (halfSource z)) j k (hδ.trans_le hp)
  calc
    _ ≤ ∑' w, ‖jet odd M R r (halfSource z) w j k p‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' w, D*‖TernaryThetaRectangularEvenKernel.term M R r (halfSource z) τ w‖ :=
      hs.tsum_le_tsum (hb (halfSource z) p hp)
        ((TernaryThetaRectangularEvenKernel.summable M R r (halfSource z) τ).norm.mul_left D)
    _ = D*‖TernaryThetaRectangularEvenKernel.raw M R r (halfSource z) τ‖ := by
      rw [tsum_mul_left,norm_even_raw_pure M R r (halfSource z) τ hτ]
    _ = _ := by
      rw [TernaryThetaHalfComponentIntegrability.evenKernel,
        TernaryThetaRectangularEvenKernel.normalized,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hsqrt]
      field_simp

end DirichletWeylBound.TernaryThetaHalfJetEnvelope
