import Mathlib
import LeanEval.Chowla.ChowlaDraft.SupportedMobiusConvolution
import LeanEval.Chowla.ChowlaDraft.SupportedPolynomialCount

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Coprimality removal for multiplicative twists

Exact supported-factor convolution with a multiplicative twist, and a uniform subexponential bound on the loss from removing an original-modulus coprimality condition for any bounded twist.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
variable {F : Type*} [Field F]

/-- The coprimality-restricted Möbius value twisted by a multiplicative weight equals a sum over monic divisors whose prime factors divide the modulus (conductor descent). -/
theorem coprime_moebius_twist_supported {f : F[X]} (hf : f.Monic) (N : F[X]) (χ : F[X] →* ℂ) :
    (if IsCoprime f N then (moebius f : ℂ)*χ f else 0) =
      ∑' D : monicDivisors f,
        if ∀ P ∈ (normalizedFactors D.val).toFinset, P∣N
        then χ D.val*((moebius (f/D.val) : ℂ)*χ (f/D.val)) else 0 := by
  let := finite_monicDivisors_of_ne_zero hf.ne_zero
  let := Fintype.ofFinite (monicDivisors f)
  have he := congrArg (fun z : ℝ => (z : ℂ)) (coprime_moebius_eq_supported_divisor_sum hf N)
  simp only [tsum_fintype,Complex.ofReal_sum,apply_ite,Complex.ofReal_intCast,Complex.ofReal_zero] at he
  calc
    _ = χ f*(if IsCoprime f N then (moebius f : ℂ) else 0) := by split_ifs <;> ring
    _ = χ f*∑ D : monicDivisors f,
        if ∀ P ∈ (normalizedFactors D.val).toFinset, P∣N then (moebius (f/D.val) : ℂ) else 0 := by rw [he]
    _ = _ := by
      rw [tsum_fintype,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D _
      have hχ : χ f=χ D.val*χ (f/D.val) := by
        have hm := congrArg χ (mul_monicDivisorComplement hf D)
        simpa only [map_mul,monicDivisorComplement_coe] using hm.symm
      rw [hχ]
      split_ifs <;> ring

variable [Finite F]

/-- Reindex a two-variable divisor weight by both monic factor degrees. -/
theorem tsum_monicDegree_divisors_complex (d : ℕ) (W : F[X] → F[X] → ℂ) :
    (∑' f : MonicDegree F d, ∑' M : monicDivisors (f : F[X]), W f M) =
      ∑ k ∈ Finset.range (d+1), ∑' M : MonicDegree F k,
        ∑' N : MonicDegree F (d-k), W ((N : F[X])*(M : F[X])) M := by
  let : ∀ n : ℕ, Fintype (MonicDegree F n) := fun n =>
    @Fintype.ofFinite _ (finiteMonicNatDegree (F := F) n)
  let : ∀ f : MonicDegree F d, Fintype (monicDivisors (f : F[X])) :=
    fun f => (finite_monicDivisors f.prop.1.ne_zero).fintype
  simp only [tsum_fintype]
  calc
    _ = ∑ z : (f : MonicDegree F d) × monicDivisors (f : F[X]), W z.1 z.2 :=
      (Fintype.sum_sigma _).symm
    _ = ∑ z : (k : Fin (d+1)) × (MonicDegree F k × MonicDegree F (d-k)),
        W ((z.2.1 : F[X])*(z.2.2 : F[X])) z.2.1 :=
      ((monicFactorPairsEquiv (F := F) d).sum_comp (fun z => W z.1 z.2)).symm
    _ = ∑ k : Fin (d+1), ∑ M : MonicDegree F k, ∑ N : MonicDegree F (d-k),
        W ((N : F[X])*(M : F[X])) M := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      rw [Fintype.sum_prod_type]
      simp only [mul_comm]
    _ = _ := Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      ∑ M : MonicDegree F k, ∑ N : MonicDegree F (d-k), W ((N : F[X])*(M : F[X])) M) (d+1)

omit [Finite F] in
/-- Sum over the supported subtype as an indicator-weighted degree sum. -/
theorem tsum_supportedMonicDegree (N : F[X]) (k : ℕ) (w : MonicDegree F k → ℂ) :
    (∑' D : SupportedMonicDegree N k, w D.val) =
      ∑' D : MonicDegree F k, if ∀ P ∈ (normalizedFactors D.val).toFinset, P∣N
        then w D else 0 := by
  unfold SupportedMonicDegree
  convert tsum_subtype {D : MonicDegree F k | ∀ P ∈ (normalizedFactors D.val).toFinset, P∣N} w using 1
  · congr 1
  · apply tsum_congr
    intro D
    simp only [Set.indicator_apply,Set.mem_ofPred_eq]

/-- Exact supported-factor convolution in each degree, with a multiplicative twist. -/
theorem coprime_moebius_twist_degree_convolution (N : F[X]) (d : ℕ) (χ : F[X] →* ℂ) :
    (∑' f : MonicDegree F d,
      if IsCoprime f.val N then (moebius f.val : ℂ)*χ f.val else 0) =
      ∑ k ∈ Finset.range (d+1),
        (∑' D : SupportedMonicDegree N k, χ D.val.val) *
          (∑' f : MonicDegree F (d-k), (moebius f.val : ℂ)*χ f.val) := by
  classical
  have hs (k : ℕ) := tsum_supportedMonicDegree N k (fun D => χ D.val)
  unfold SupportedMonicDegree at hs ⊢
  simp_rw [hs,Multiset.mem_toFinset]
  calc
    _ = ∑' f : MonicDegree F d, ∑' D : monicDivisors f.val,
        if ∀ P ∈ normalizedFactors D.val, P∣N
        then χ D.val*((moebius (f.val/D.val) : ℂ)*χ (f.val/D.val)) else 0 := by
      apply tsum_congr
      intro f
      simpa only [Multiset.mem_toFinset] using coprime_moebius_twist_supported f.property.1 N χ
    _ = _ := ?_

  refine Eq.trans ?_ ((tsum_monicDegree_divisors_complex d (fun f D =>
    if ∀ P ∈ normalizedFactors D, P∣N
    then χ D*((moebius (f/D) : ℂ)*χ (f/D)) else 0)).trans ?_)
  · apply tsum_congr
    intro f
    apply tsum_congr
    intro D
    split_ifs <;> rfl
  · apply Finset.sum_congr rfl
    intro k hk
    let := Fintype.ofFinite (MonicDegree F k)
    let := Fintype.ofFinite (MonicDegree F (d-k))
    have hdiv (D : MonicDegree F k) (f : MonicDegree F (d-k)) :
        f.val*D.val/D.val=f.val := by
      exact (EuclideanDomain.div_eq_iff_eq_mul_of_dvd _ _ _ D.property.1.ne_zero
        (dvd_mul_left _ _)).mpr (mul_comm _ _)
    simp_rw [hdiv]
    rw [← tsum_mul_right]
    apply tsum_congr
    intro D
    split_ifs
    · exact tsum_mul_left
    · simp

/-- Removing an original-modulus coprimality condition costs only the number of
supported factors; the character sums retain their cancellation. -/
theorem norm_coprime_moebius_twist_le_supported (N : F[X]) (d : ℕ) (χ : F[X] →* ℂ)
    (hχ : ∀ f : F[X], f.Monic → ‖χ f‖≤1) {B : ℝ} (_hB : 0≤ B)
    (hb : ∀ j≤ d, ‖∑' f : MonicDegree F j, (moebius f.val : ℂ)*χ f.val‖≤ B) :
    ‖∑' f : MonicDegree F d,
      if IsCoprime f.val N then (moebius f.val : ℂ)*χ f.val else 0‖ ≤
      (∑ k ∈ Finset.range (d+1), (Nat.card (SupportedMonicDegree N k) : ℝ))*B := by
  rw [coprime_moebius_twist_degree_convolution, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_mul]
  have hc : ‖∑' D : SupportedMonicDegree N k, χ D.val.val‖ ≤
      (Nat.card (SupportedMonicDegree N k) : ℝ) := by
    let := Fintype.ofFinite (SupportedMonicDegree N k)
    rw [tsum_fintype, Nat.card_eq_fintype_card]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ D : SupportedMonicDegree N k, (1 : ℝ) :=
        Finset.sum_le_sum (fun D _ => hχ D.val.val D.val.property.1)
      _ = _ := by simp
  exact mul_le_mul hc (hb _ (Nat.sub_le _ _)) (norm_nonneg _) (Nat.cast_nonneg _)

/-- Uniform subexponential coprimality-removal loss for any bounded multiplicative twist. -/
theorem norm_coprime_moebius_twist_le (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0< C ∧ ∀ N : F[X], N≠0 → ∀ d : ℕ, ∀ χ : F[X] →* ℂ,
      (∀ f : F[X], f.Monic → ‖χ f‖≤1) → ∀ B : ℝ, 0≤ B →
      (∀ j≤ d, ‖∑' f : MonicDegree F j, (moebius f.val : ℂ)*χ f.val‖≤ B) →
      ‖∑' f : MonicDegree F d,
        if IsCoprime f.val N then (moebius f.val : ℂ)*χ f.val else 0‖ ≤
        C*(Nat.card F : ℝ)^(η*((N.natDegree : ℝ)+d))*B := by
  obtain ⟨C,hC,hcount⟩ := sum_card_supportedMonicDegree_le (F := F) η hη
  refine ⟨C,hC,fun N hN d χ hχ B hB hb => ?_⟩
  exact (norm_coprime_moebius_twist_le_supported N d χ hχ hB hb).trans
    (mul_le_mul_of_nonneg_right (hcount N hN d) hB)

end ChowlaAndTwinPrimeOverFqT
