module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedCoordinateGradient
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePermutationRapidBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.RapidPeterssonPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineProjectedPairBounds
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
open TernaryThetaPrincipalDomain TernaryThetaDomainPairing TernaryThetaAffineProjectedRegularity
open TernaryThetaAffineProjectedKernelDifferential

lemma raw_bound (odd : Bool) (N : ℕ) [NeZero N] (F : ℍ → ℂ)
    (hF : Continuous F) (hd : AllCuspDecay F) (r : Residues (width N) (period N))
    {δ : ℝ} (hδ : 0 < δ) (j k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ domain N, ∀ p : ℝ × ℝ, δ ≤ p.2 →
      ‖star (F z)*kernelJet odd N r z j k p‖ ≤ B := by
  have h (s : Residues (width N) (period N)) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ p : ℍ × (ℝ × ℝ), p.1 ∈ domain N ∧ δ ≤ p.2.2 →
        (1:ℝ)*‖star (F p.1)*PlaneJetSeries.sumJet
          (TernaryThetaRectangularTauJets.jet odd (width N) (period N) s (TernaryThetaSelectedDilation.halfSource p.1)) j k p.2‖ ≤ B := by
    obtain ⟨C,hC,τ,hb⟩ := TernaryThetaHalfJetEnvelope.sumJet_bound odd (width N) (period N) s hδ j k
    have hc : Continuous (fun z => TernaryThetaHalfComponentIntegrability.evenKernel (width N) (period N) s z τ) :=
      (TernaryThetaHalfComponentIntegrability.continuous_evenKernel _ _ s).comp (continuous_id.prodMk continuous_const)
    have hg : FiniteTileDecayPairing.PolynomialGrowth
        (fun z => TernaryThetaHalfComponentIntegrability.evenKernel (width N) (period N) s z τ) 6 := by
      intro σ
      obtain ⟨B,hB,h⟩ := TernaryThetaHalfCuspBounds.even_normalized_bound (width N) (period N) s σ τ.im_pos τ.im
      exact ⟨B,hB,fun z hx hy => h z hx hy τ le_rfl le_rfl⟩
    obtain ⟨B,hB,hB'⟩ := FiniteTileDecayPairing.domain_bound N F _ hF hc hd 6 hg
    refine ⟨C*B,mul_nonneg hC hB,?_⟩
    intro p hp
    rw [one_mul,norm_mul]
    calc
      _ ≤ ‖star (F p.1)‖*(C*‖TernaryThetaHalfComponentIntegrability.evenKernel (width N) (period N) s p.1 τ‖) :=
        mul_le_mul_of_nonneg_left (hb p.1 p.2 hp.2) (norm_nonneg _)
      _ = C*‖star (F p.1)*TernaryThetaHalfComponentIntegrability.evenKernel (width N) (period N) s p.1 τ‖ := by rw [norm_mul];ring
      _ ≤ C*B := mul_le_mul_of_nonneg_left (hB' p.1 hp.1) hC
  choose B hB hb using h
  refine ⟨‖(Fintype.card (image N):ℂ)⁻¹‖ * ∑ g : image N, B (g.val r),
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun g _ => hB (g.val r))),?_⟩
  intro z hz p hp
  have he : star (F z)*kernelJet odd N r z j k p = (Fintype.card (image N):ℂ)⁻¹ *
      ∑ g : image N, star (F z)*PlaneJetSeries.sumJet
        (TernaryThetaRectangularTauJets.jet odd (width N) (period N) (g.val r) (TernaryThetaSelectedDilation.halfSource z)) j k p := by
    change star (F z)*((Fintype.card (image N):ℂ)⁻¹ * ∑ g : image N, _) = _
    rw [←Finset.mul_sum]
    ring
  rw [he,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun g _ => by simpa only [one_mul] using hb (g.val r) (z,p) ⟨hz,hp⟩)

lemma weighted_kernel (odd : Bool) (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) (z τ : ℍ) :
    (RapidPeterssonPairing.weight odd τ : ℂ)*kernel odd N r z τ =
      (τ.im : ℂ)*kernelJet odd N r z 0 0 (τ.re,τ.im) := by
  cases odd
  · simp only [RapidPeterssonPairing.weight,kernel,Bool.false_eq_true,↓reduceIte,even_kernel_eq,
      TernaryThetaCosetTauDifferential.normalizedJet]
    rw [←mul_assoc,←Complex.ofReal_mul,Real.mul_self_sqrt τ.im_pos.le]
  · simp only [RapidPeterssonPairing.weight,kernel,↓reduceIte,odd_kernel_eq,
      TernaryThetaRamifiedOddTauDifferential.normalizedJet,OddSqrtProductDifferential.value,Complex.ofReal_inv]
    have hs : (Real.sqrt τ.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr τ.im_pos).ne'
    field_simp

end DirichletWeylBound.TernaryThetaAffineProjectedPairBounds
