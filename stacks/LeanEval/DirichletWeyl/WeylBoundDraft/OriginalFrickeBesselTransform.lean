module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeSelectedProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeEisensteinTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeChannelParseval

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFrickeBesselTransform
open Complex MeasureTheory Set PoincareDomainL2 OriginalPoincareBessel
open PoincareUnfolding EisensteinCriticalDomain HyperbolicQuotient
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma coordinate_coefficient (n : ℤ) (φ : ℝ → ℂ) (t y : ℝ) (hy : 0<y) :
    (∫ x : ℝ in 0..1, coordinateSeedPair n φ
      (FrickeEisensteinContinuation.value χ (criticalPoint t)) x y) =
    φ y/(y:ℂ)^2*conj (FrickeEisensteinContinuation.coefficient χ n y hy (criticalPoint t)) := by
  rw [FrickeEisensteinContinuation.coefficient]
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  rw [← integral_conj,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only
  rw [coordinateSeedPair_at_point n φ _ x y hy]
  simp only [map_mul,PoincareFourier.phase,← Complex.exp_conj]
  simp only [map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  unfold PoincareFourier.point
  ring_nf

/-- Actual quotient pairing in the literal square-root K-Bessel normalization. -/
theorem integral_eq (hχ : χ^2≠1) (n : ℕ) (hn : 0<n)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Icc a b) (t : ℝ) :
    (∫ z in gamma0Domain q, conj (FrickeEisensteinContinuation.value χ (criticalPoint t) z)*
      value χ (n:ℤ) φ hφ ha hs z)=
    conj (OriginalFrickeSelectedProduct.scalar χ t n)*transform (I*(t:ℂ)) (n:ℤ) φ := by
  have h := (compact_seed_poincare_unfolding χ (n:ℤ) φ
    (FrickeEisensteinContinuation.value χ (criticalPoint t))
    (FrickeEisensteinPairing.critical_automorphic χ hχ t) hφ
    (FrickeEisensteinPairing.continuous_spatial χ (criticalPoint t)) ha hs).2
  calc
    _ = ∫ z in gamma0Domain q, PoincareSeries.series χ (n:ℤ) φ z*
        conj (FrickeEisensteinContinuation.value χ (criticalPoint t) z) := by
      apply integral_congr_ae
      filter_upwards [value_ae χ (n:ℤ) φ hφ ha hs] with z hz
      rw [hz,mul_comm]
    _ = _ := h
    _ = _ := by
      rw [transform,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only
      rw [coordinate_coefficient χ (n:ℤ) φ t y hy,
        OriginalFrickeSelectedProduct.fourier χ hχ t n hn y hy,map_mul]
      ring

/-- The genuine cusp-zero channel transform is the actual Fourier scalar times the K transform. -/
theorem standardTransform_ae (hχ : χ^2≠1) (n : ℕ) (hn : 0<n)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Icc a b) :
    OriginalFrickeChannel.standardTransform χ hχ (value χ (n:ℤ) φ hφ ha hs) =ᵐ[volume]
      fun t => conj (OriginalFrickeSelectedProduct.scalar χ t n)*transform (I*(t:ℂ)) (n:ℤ) φ := by
  exact (OriginalFrickeEisensteinTransform.standardTransform_ae χ hχ (n:ℤ) φ hφ ha hs).trans
    (ae_of_all _ (integral_eq χ hχ n hn φ hφ ha hs))

/-- The actual spectral density has an integrable square, with no assumed spectral estimate. -/
theorem integrable_norm_sq (hχ : χ^2≠1) (n : ℕ) (hn : 0<n)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Icc a b) :
    Integrable (fun t : ℝ => ‖OriginalFrickeSelectedProduct.scalar χ t n‖^2*
      ‖transform (I*(t:ℂ)) (n:ℤ) φ‖^2) := by
  have hi := OriginalFrickeChannel.integrable_norm_sq χ hχ (value χ (n:ℤ) φ hφ ha hs)
  apply hi.congr
  filter_upwards [standardTransform_ae χ hχ n hn φ hφ ha hs] with t ht
  rw [ht,norm_mul,norm_conj,mul_pow]

/-- Exact original projected norm with the genuine Fourier scalar and K transform. -/
theorem projected_norm_sq (hχ : χ^2≠1) (n : ℕ) (hn : 0<n)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Icc a b) :
    ‖OriginalFrickeChannel.projection χ hχ (value χ (n:ℤ) φ hφ ha hs)‖^2 =
    (2*Real.pi)⁻¹*(∫ t : ℝ, ‖OriginalFrickeSelectedProduct.scalar χ t n‖^2*
      ‖transform (I*(t:ℂ)) (n:ℤ) φ‖^2) := by
  rw [OriginalFrickeChannel.integral_norm_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards [standardTransform_ae χ hχ n hn φ hφ ha hs] with t ht
  rw [ht,norm_mul,norm_conj,mul_pow]

/-- The actual cusp sum and explicit cusp-zero Bessel density are bounded by the original geometric Gram. -/
theorem poincare_bessel (hχ : χ^2≠1) {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ))
    (n : ℕ) (hn : 0<n) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Icc a b) :
    (∑' i, ‖OriginalPoincareParseval.coefficient χ e (value χ (n:ℤ) φ hφ ha hs) i‖^2)+
      (2*Real.pi)⁻¹*(∫ t : ℝ, ‖OriginalFrickeSelectedProduct.scalar χ t n‖^2*
        ‖transform (I*(t:ℂ)) (n:ℤ) φ‖^2) ≤
      (PoincareGram.gram χ (n:ℤ) (n:ℤ) φ φ).re := by
  have h := OriginalFrickeChannelParseval.poincare_bessel χ hχ e (n:ℤ) φ hφ ha hs
  have hi : (∫ t : ℝ, ‖OriginalFrickeChannel.standardTransform χ hχ
      (value χ (n:ℤ) φ hφ ha hs) t‖^2)=
      ∫ t : ℝ, ‖OriginalFrickeSelectedProduct.scalar χ t n‖^2*
        ‖transform (I*(t:ℂ)) (n:ℤ) φ‖^2 := by
    apply integral_congr_ae
    filter_upwards [standardTransform_ae χ hχ n hn φ hφ ha hs] with t ht
    rw [ht,norm_mul,norm_conj,mul_pow]
  rwa [hi] at h

end DirichletWeylBound.OriginalFrickeBesselTransform
