module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticFrickePoincareTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticFrickeConsumer
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeFiniteBessel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticFrickeBesselTransform
open Complex MeasureTheory Set PoincareDomainL2 OriginalPoincareBessel PoincareUnfolding
open EisensteinCriticalDomain HyperbolicQuotient OriginalFrickeSelectedProduct
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma fourier (t : ℝ) (ht : t ≠ 0) (n : ℕ) (hn : 0 < n) (y : ℝ) (hy : 0 < y) :
    FrickeEisensteinContinuation.coefficient χ (n:ℤ) y hy (criticalPoint t) =
      scalar χ t n * profile (I * (t:ℂ)) (n:ℤ) y := by
  rw [QuadraticLevelOneFricke.coefficient_critical_all χ (Int.natCast_ne_zero.mpr hn.ne') y hy t ht,
    FrickeEisensteinCoefficient.extension, critical_shift, critical_double]
  simp only [Int.cast_natCast, abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n)]
  unfold scalar profile
  simp only [Int.cast_natCast, Complex.ofReal_natCast, abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n)]
  ring

lemma integral_eq (n : ℕ) (hn : 0 < n) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0 < a) (hs : Function.support φ ⊆ Icc a b) (t : ℝ) (ht : t ≠ 0) :
    (∫ z in gamma0Domain q, conj (FrickeEisensteinContinuation.value χ (criticalPoint t) z) *
      value χ (n:ℤ) φ hφ ha hs z) =
      conj (scalar χ t n) * transform (I * (t:ℂ)) (n:ℤ) φ := by
  have h := (compact_seed_poincare_unfolding χ (n:ℤ) φ
    (FrickeEisensteinContinuation.value χ (criticalPoint t))
    (QuadraticFrickeConsumer.critical_automorphic χ t ht) hφ
    (FrickeEisensteinPairing.continuous_spatial χ (criticalPoint t)) ha hs).2
  calc
    _ = ∫ z in gamma0Domain q, PoincareSeries.series χ (n:ℤ) φ z *
        conj (FrickeEisensteinContinuation.value χ (criticalPoint t) z) := by
      apply integral_congr_ae
      filter_upwards [value_ae χ (n:ℤ) φ hφ ha hs] with z hz
      rw [hz, mul_comm]
    _ = _ := h
    _ = _ := by
      rw [transform, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only
      rw [OriginalFrickeBesselTransform.coordinate_coefficient χ (n:ℤ) φ t y hy,
        fourier χ t ht n hn y hy, map_mul]
      ring

lemma standardTransform_ae (hχ : χ ^ 2 = 1) (n : ℕ) (hn : 0 < n)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) :
    QuadraticFrickeChannel.standardTransform χ (value χ (n:ℤ) φ hφ ha hs) =ᵐ[volume]
      fun t => conj (scalar χ t n) * transform (I * (t:ℂ)) (n:ℤ) φ := by
  filter_upwards [QuadraticFrickePoincareTransform.standardTransform_ae_pair χ hχ
    (Int.natCast_ne_zero.mpr hn.ne') φ hφ ha hs,
    show ∀ᵐ t : ℝ ∂volume, t ≠ 0 from by simp [ae_iff]] with t he ht
  rw [he, QuadraticFrickeConsumer.conj_pair_eq_integral χ (n:ℤ) φ hφ ha hs t ht,
    integral_eq χ n hn φ hφ ha hs t ht]

variable (hχ : χ ^ 2 = 1) {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℕ)
  (φ : κ → ℝ → ℂ) (hφ : ∀ i, Continuous (φ i)) {l u : ℝ} (hl : 0 < l)
  (hs : ∀ i, Function.support (φ i) ⊆ Icc l u)

include hχ in
lemma standard_vector (hn : ∀ i ∈ s, 0 < n i) :
    QuadraticFrickeChannel.standardTransform χ
      (OriginalFrickeFiniteBessel.twistedVector χ s a n φ hφ hl hs) =ᵐ[volume]
      fun t => conj (FrickeEisensteinCoefficient.prefactor χ (criticalPoint t)) *
        OriginalFrickeFiniteBessel.polynomial χ s a n φ t := by
  have h := QuadraticFrickeChannel.standard_sum χ s (fun i => a i * conj (χ (n i:ZMod q)))
    (fun i => value χ (n i:ℤ) (φ i) (hφ i) hl (hs i))
  have he := ae_all_iff.mpr (fun i : {i // i ∈ s} =>
    standardTransform_ae χ hχ (n i) (hn i i.property) (φ i) (hφ i) hl (hs i))
  filter_upwards [h, he] with t ht he
  change QuadraticFrickeChannel.standardTransform χ (∑ i ∈ s, (a i * conj (χ (n i:ZMod q))) •
    value χ (n i:ℤ) (φ i) (hφ i) hl (hs i)) t = _
  rw [ht, OriginalFrickeFiniteBessel.polynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [he ⟨i, hi⟩]
  have hc := congrArg (starRingEnd ℂ) (twisted_scalar χ t (n i))
  simp only [map_mul] at hc
  calc
    _ = a i * (conj (χ (n i:ZMod q)) * conj (scalar χ t (n i))) *
        transform (I * (t:ℂ)) (n i:ℤ) (φ i) := by ring
    _ = _ := by rw [hc]; ring

end DirichletWeylBound.QuadraticFrickeBesselTransform
