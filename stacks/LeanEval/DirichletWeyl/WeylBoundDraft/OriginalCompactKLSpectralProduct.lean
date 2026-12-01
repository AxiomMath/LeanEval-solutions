module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactKLSpectralProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareKLSeed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCompactKLSpectralProduct
open Complex MeasureTheory Set PositiveWeightedL2Core KLHilbertMeasures
open scoped ComplexConjugate

/-- Every actual compact positive-height seed has this literal square-root-normalized spatial core. -/
def spatialCore (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ⊆Icc a b) : core := by
  let c : ℝ := 2*Real.pi
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨fun x : Positive => φ ((x:ℝ)/c)/(Real.sqrt ((x:ℝ)/c):ℂ),?_,?_⟩
  · exact (hφ.comp (continuous_subtype_val.div_const c)).div
      (continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_subtype_val.div_const c)))
      (fun x => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos x.property hc)).ne')
  · have hK : IsCompact ((Subtype.val : Positive → ℝ) ⁻¹' Icc (c*a) (c*max a b)) :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' isCompact_Icc
        (by simpa only [Subtype.range_val] using
          (show Icc (c*a) (c*max a b)⊆Ioi 0 from fun x hx => (mul_pos hc ha).trans_le hx.1))
    apply HasCompactSupport.intro hK
    intro x hx
    have hz : φ ((x:ℝ)/c)=0 := by
      by_contra hz
      have hb := hs hz
      apply hx
      constructor
      · simpa only [mul_comm] using (le_div_iff₀ hc).mp hb.1
      · simpa only [mul_comm] using (div_le_iff₀ hc).mp (hb.2.trans (le_max_right a b))
    rw [hz,zero_div]

/-- Recover the actual seed at every positive height; no replacement transform is introduced. -/
lemma seed_eq (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ⊆Icc a b) {y : ℝ} (hy : 0<y) :
    PoincareKLSeed.seed (2*Real.pi) (extend (spatialCore φ hφ ha hs)) y=φ y := by
  have hp : 0<2*Real.pi*y := by positivity
  rw [PoincareKLSeed.seed,extend_apply (spatialCore φ hφ ha hs) ⟨_,hp⟩]
  change (Real.sqrt y:ℂ)*(φ ((2*Real.pi*y)/(2*Real.pi))/
    (Real.sqrt ((2*Real.pi*y)/(2*Real.pi)):ℂ))=φ y
  have hc : 2*Real.pi≠0 := by positivity
  rw [mul_div_cancel_left₀ y hc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne')]

/-- Exact equality between the actual original transform and the actual compact KL integral. -/
lemma transform_eq (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ⊆Icc a b) (t : ℝ) :
    OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ=
      CompactKLSpectralProduct.forward (spatialCore φ hφ ha hs) t := by
  let f := spatialCore φ hφ ha hs
  have hforward : CompactKLSpectralProduct.forward f t=PoincareKLSeed.forward (extend f) t := by
    have h := KLIntegrableForward.raw_eq_integral (extend f) t
    simp only [extend_apply] at h
    change _=∫x in Ioi (0:ℝ),extend f x/(x:ℂ)*BesselK.K (I*(t:ℂ)) x
    change KLIntegrableForward.raw f.val t=_
    rw [h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    ring
  rw [hforward,←PoincareKLSeed.transform_eq]
  unfold OriginalPoincareBessel.transform
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only [f]
  rw [seed_eq φ hφ ha hs hy]

/-- The proposed J spectral side is genuinely absolutely convergent for every actual compact
positive-height continuous seed pair, before the still separate kernel diagonalization. -/
theorem integrable_kernel (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d x : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) (hx : 0<x) :
    Integrable (fun t : ℝ => (t:ℂ)*BesselJ.J (I*(2*t:ℝ)) x*
      OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ*
      conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ)) := by
  simp_rw [transform_eq φ hφ ha hφs, transform_eq ψ hψ hc hψs]
  exact CompactKLSpectralProduct.integrable_kernel (spatialCore φ hφ ha hφs) (spatialCore ψ hψ hc hψs) hx

end DirichletWeylBound.OriginalCompactKLSpectralProduct
