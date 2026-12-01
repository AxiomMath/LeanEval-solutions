module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCenteredJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCuspPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaCenteredJetBounds
open UpperHalfPlane Complex Set
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorKernel
open TernaryThetaRectangularTauJets TernaryThetaSelectedDilation TernaryThetaPartialDerivatives
open TernaryThetaMajorant

lemma norm_jet_half (odd : Bool) (M R : ℕ) (r : Residues M R) (z : ℍ)
    (w : Fin 3 → ℤ) (j k : ℕ) (p : ℝ × ℝ) :
    ‖jet odd M R r z w j k p‖ =
      Real.exp (-Real.pi*p.2*majorant z (point M R r w)) * ‖jet odd M R r z w j k (p.1,p.2/2)‖ := by
  have he : Real.exp (-(2*Real.pi*p.2)*majorant z (point M R r w)) =
      Real.exp (-Real.pi*p.2*majorant z (point M R r w)) *
        Real.exp (-(2*Real.pi*(p.2/2))*majorant z (point M R r w)) := by
    rw [←Real.exp_add]
    congr 1
    ring
  simp only [jet,norm_mul,TernaryThetaCosetTauRegularity.norm_scalarTerm]
  rw [he]
  ring

/-- Every centered mixed jet has arbitrary inverse-power decay whenever the actual nonzero lattice has a majorant gap. -/
lemma pointwise_bound (odd : Bool) (M R : ℕ) (r : Residues M R)
    {δ : ℝ} (hδ : 0 < δ) (j k n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ τ : ℍ, τ.re = 0 ∧ ∀ z : ℍ, ∀ a : ℝ, 0 < a →
      (∀ w : Fin 3 → ℤ, point M R r w ≠ 0 → a ≤ majorant (halfSource z) (point M R r w)) →
      ∀ p : ℝ × ℝ, δ ≤ p.2 → ∀ w : Fin 3 → ℤ,
        p.2^n * ‖TernaryThetaCenteredJets.term odd M R r z w j k p‖ ≤
          (D / a^n) * ‖TernaryThetaRectangularEvenKernel.term M R r (halfSource z) τ w‖ := by
  obtain ⟨C,hC,τ,hτ,hb⟩ := TernaryThetaRectangularTauJets.pointwise_bound odd M R r (half_pos hδ) j k
  refine ⟨C*(n.factorial:ℝ)/Real.pi^n,by positivity,τ,hτ,?_⟩
  intro z a ha hgap p hp w
  have hv : 0 < p.2 := hδ.trans_le hp
  by_cases hw : point M R r w = 0
  · simp only [TernaryThetaCenteredJets.term,hw,↓reduceIte,norm_zero,mul_zero]
    positivity
  rw [TernaryThetaCenteredJets.term,ite_eq_right (by simpa using hw),norm_jet_half]
  have hexp : Real.exp (-Real.pi*p.2*majorant (halfSource z) (point M R r w)) ≤
      Real.exp (-(Real.pi*a)*p.2) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hgap w hw) (mul_nonneg Real.pi_pos.le hv.le)
    nlinarith
  have hpoly := TernaryThetaCuspPairing.polynomial_exp_bound (mul_pos Real.pi_pos ha) n hv.le
  calc
    _ ≤ p.2^n * (Real.exp (-(Real.pi*a)*p.2) *
        (C*‖TernaryThetaRectangularEvenKernel.term M R r (halfSource z) τ w‖)) := by
      gcongr
      exact hb (halfSource z) (p.1,p.2/2) (by dsimp;linarith) w
    _ = (p.2^n*Real.exp (-(Real.pi*a)*p.2)) *
        (C*‖TernaryThetaRectangularEvenKernel.term M R r (halfSource z) τ w‖) := by ring
    _ ≤ ((n.factorial:ℝ)/(Real.pi*a)^n) *
        (C*‖TernaryThetaRectangularEvenKernel.term M R r (halfSource z) τ w‖) :=
      mul_le_mul_of_nonneg_right hpoly (mul_nonneg hC (norm_nonneg _))
    _ = _ := by rw [mul_pow];ring

lemma sum_bound (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R)
    {δ : ℝ} (hδ : 0 < δ) (j k n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ τ : ℍ, ∀ z : ℍ, ∀ a : ℝ, 0 < a →
      (∀ w : Fin 3 → ℤ, point M R r w ≠ 0 → a ≤ majorant (halfSource z) (point M R r w)) →
      ∀ p : ℝ × ℝ, δ ≤ p.2 →
        p.2^n * ‖TernaryThetaCenteredJets.sum odd M R r z j k p‖ ≤
          (D / a^n) * ‖TernaryThetaHalfComponentIntegrability.evenKernel M R r z τ‖ := by
  obtain ⟨C,hC,τ,hτ,hb⟩ := pointwise_bound odd M R r hδ j k n
  have hsqrt : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr τ.im_pos
  refine ⟨C / Real.sqrt τ.im,by positivity,τ,?_⟩
  intro z a ha hgap p hp
  have hs := (TernaryThetaCenteredJets.summable odd M R r z j k (hδ.trans_le hp)).norm
  calc
    _ ≤ p.2^n * ∑' w, ‖TernaryThetaCenteredJets.term odd M R r z w j k p‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) (pow_nonneg (hδ.trans_le hp).le n)
    _ = ∑' w, p.2^n * ‖TernaryThetaCenteredJets.term odd M R r z w j k p‖ := tsum_mul_left.symm
    _ ≤ ∑' w, (C/a^n) * ‖TernaryThetaRectangularEvenKernel.term M R r (halfSource z) τ w‖ :=
      (hs.mul_left _).tsum_le_tsum (hb z a ha hgap p hp)
        ((TernaryThetaRectangularEvenKernel.summable M R r (halfSource z) τ).norm.mul_left _)
    _ = (C/a^n)*‖TernaryThetaRectangularEvenKernel.raw M R r (halfSource z) τ‖ := by
      rw [tsum_mul_left,TernaryThetaHalfJetEnvelope.norm_even_raw_pure M R r (halfSource z) τ hτ]
    _ = _ := by
      rw [TernaryThetaHalfComponentIntegrability.evenKernel,TernaryThetaRectangularEvenKernel.normalized,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      field_simp

end DirichletWeylBound.TernaryThetaCenteredJetBounds
