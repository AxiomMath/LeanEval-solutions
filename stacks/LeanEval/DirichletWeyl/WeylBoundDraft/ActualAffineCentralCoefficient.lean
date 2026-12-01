module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualAffineCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualAffineFiniteTransfer
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSplitRayCentralSlope
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedEvenSplitPeriod
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaRamifiedSplitPeriod
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalAngularProfiles
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalAngularGaussianOrbits
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualEvenSplitGaussianAsymptotic
public import LeanEval.DirichletWeyl.WeylBoundDraft.AngularGaussianPositiveHeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualAffineCentralCoefficient
open Complex UpperHalfPlane MeasureTheory Set AngularGaussianWeights OriginalAngularProfiles
open TernaryThetaPrincipalDomain TernaryThetaRamifiedSplitPeriod
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
variable (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι)

/-- Complete affine even coefficient: actual positive orbit count and original central datum. -/
lemma even (hk : B.parity k=1) (hχ : χ (-1)=1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0)
    (v : ℝ) (hv : 0<v) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1
      (TernaryThetaAffineEvenLift.actual χ (B.vector k) (B.lam k) (B.he k)) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*(Real.sqrt v:ℂ)*(AffineFiniteRationalTransfer.count q:ℂ)*
        (evenWeight (B.lam k) v:ℂ)*star (evenCoefficient B k) := by
  rw [ActualAffineCoefficients.even_original χ (B.vector k) (B.lam k) (B.he k) (B.e k).property v hv]
  have h := OriginalAngularGaussianOrbits.basis_even B k hk hχ hρ v hv
  rw [(TernaryThetaRamifiedEvenSplitPeriod.actual_orbit_eq χ (B.vector k) (B.lam k)
    (B.he k) (B.e k).property v hv).2] at h
  rw [h]
  ring

/-- Complete affine odd coefficient: exact v^(3/2), signed Gaussian and original central slope. -/
lemma odd (hk : B.parity k=1) (hχ : χ (-1)= -1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0)
    (v : ℝ) (hv : 0<v) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1
      (ActualThetaAffineOddLift.lift χ (B.vector k) (B.lam k) (B.he k)) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*(AffineFiniteRationalTransfer.count q:ℂ)*
        (oddWeight (B.lam k) v:ℂ)*star (oddCoefficient B k) := by
  rw [ActualAffineCoefficients.odd_original χ (B.vector k) (B.lam k) (B.he k) (B.e k).property v hv]
  have h := OriginalAngularGaussianOrbits.basis_odd B k hk hχ hρ v hv
  rw [(ActualThetaRamifiedSplitPeriod.diagonal_orbit B k v hv).2] at h
  rw [h]
  ring

lemma even_zero_iff (hk : B.parity k=1) (hχ : χ (-1)=1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0)
    (v : ℝ) (hv : 0<v) (hw : evenWeight (B.lam k) v≠0) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1
      (TernaryThetaAffineEvenLift.actual χ (B.vector k) (B.lam k) (B.he k)) v hv=0 ↔
      B.central k=0 := by
  have hcov : (coveringDegree (q*q):ℂ)⁻¹≠0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (coveringDegree_pos (q*q)).ne')
  have hs : (Real.sqrt v:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv).ne'
  have hw' : (evenWeight (B.lam k) v:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hw
  rw [even B k hk hχ hρ v hv]
  simp only [mul_eq_zero,hcov,hs,hw',ActualAffineFiniteTransfer.count_ne_zero (q:=q),false_or,star_eq_zero]
  have h0 := OriginalAngularProfiles.basis_even B k hk hχ hρ 0
  rw [(LegendreODEProfiles.U_initial (B.lam k)).1,mul_one] at h0
  rw [←h0]
  exact ActualEvenSplitGaussianAsymptotic.origin_zero_iff B k hk hχ hρ

lemma odd_zero_iff (hk : B.parity k=1) (hχ : χ (-1)= -1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0)
    (v : ℝ) (hv : 0<v) (hw : oddWeight (B.lam k) v≠0) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1
      (ActualThetaAffineOddLift.lift χ (B.vector k) (B.lam k) (B.he k)) v hv=0 ↔
      B.central k=0 := by
  have hcov : (coveringDegree (q*q):ℂ)⁻¹≠0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (coveringDegree_pos (q*q)).ne')
  have hs : ((v^(3/2:ℝ):ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hv _).ne'
  have hw' : (oddWeight (B.lam k) v:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hw
  rw [odd B k hk hχ hρ v hv]
  simp only [mul_eq_zero,hcov,hs,hw',ActualAffineFiniteTransfer.count_ne_zero (q:=q),false_or,star_eq_zero]
  unfold oddCoefficient
  rw [←(ActualSplitRayCentralSlope.basis_hasDerivAt_zero B k hk hχ hρ).deriv]
  exact ActualSplitRayCentralSlope.basis_deriv_zero_iff B k hk hχ hρ

lemma even_exists_above (hk : B.parity k=1) (hχ : χ (-1)=1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) (H : ℝ) :
    ∃v : ℝ,∃hv : 0<v,H<v ∧ 0<evenWeight (B.lam k) v ∧
      (TernaryThetaKernelCoefficient.coefficient (q*q) 0 1
        (TernaryThetaAffineEvenLift.actual χ (B.vector k) (B.lam k) (B.he k)) v hv=0 ↔ B.central k=0) := by
  obtain ⟨v,hH,hv,hw,_⟩ := AngularGaussianPositiveHeight.exists_above (B.lam k) H
  exact ⟨v,hv,hH,hw,even_zero_iff B k hk hχ hρ v hv hw.ne'⟩

lemma odd_exists_above (hk : B.parity k=1) (hχ : χ (-1)= -1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) (H : ℝ) :
    ∃v : ℝ,∃hv : 0<v,H<v ∧ 0<oddWeight (B.lam k) v ∧
      (TernaryThetaKernelCoefficient.coefficient (q*q) 0 1
        (ActualThetaAffineOddLift.lift χ (B.vector k) (B.lam k) (B.he k)) v hv=0 ↔ B.central k=0) := by
  obtain ⟨v,hH,hv,_,hw⟩ := AngularGaussianPositiveHeight.exists_above (B.lam k) H
  exact ⟨v,hv,hH,hw,odd_zero_iff B k hk hχ hρ v hv hw.ne'⟩

lemma even_nonzero_above (hk : B.parity k=1) (hχ : χ (-1)=1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0)
    (hL : B.central k≠0) (H : ℝ) : ∃τ : ℍ,H<τ.im ∧
      TernaryThetaAffineEvenLift.actual χ (B.vector k) (B.lam k) (B.he k) τ≠0 := by
  obtain ⟨v,hv,hH,_,hz⟩ := even_exists_above B k hk hχ hρ H
  have hn := fun h=>hL (hz.mp h)
  by_contra h
  push Not at h
  apply hn
  unfold TernaryThetaKernelCoefficient.coefficient
  apply integral_eq_zero_of_ae
  filter_upwards [] with x
  rw [h (TernaryThetaKernelCoefficient.horizontal v hv x) hH,mul_zero]
  rfl

lemma odd_nonzero_above (hk : B.parity k=1) (hχ : χ (-1)= -1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0)
    (hL : B.central k≠0) (H : ℝ) : ∃τ : ℍ,H<τ.im ∧
      ActualThetaAffineOddLift.lift χ (B.vector k) (B.lam k) (B.he k) τ≠0 := by
  obtain ⟨v,hv,hH,_,hz⟩ := odd_exists_above B k hk hχ hρ H
  have hn := fun h=>hL (hz.mp h)
  by_contra h
  push Not at h
  apply hn
  unfold TernaryThetaKernelCoefficient.coefficient
  apply integral_eq_zero_of_ae
  filter_upwards [] with x
  rw [h (TernaryThetaKernelCoefficient.horizontal v hv x) hH,mul_zero]
  rfl

end DirichletWeylBound.ActualAffineCentralCoefficient
