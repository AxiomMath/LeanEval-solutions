import Mathlib
import LeanEval.Chowla.ChowlaDraft.FiniteCounting
import LeanEval.Chowla.ChowlaDraft.MobiusDivisorSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Exact sums of polynomial Möbius on monic degree strata. -/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F]

/-- The finite carrier of monic polynomials with a specified natural degree. -/
abbrev MonicDegree (F : Type*) [Field F] (d : ℕ) :=
  {f : F[X] // f.Monic ∧ f.natDegree = d}

/-- Multiplication identifies pairs of monic factors with a monic polynomial and divisor. -/
noncomputable def monicFactorPairsEquiv (d : ℕ) :
    ((i : Fin (d + 1)) × (MonicDegree F i × MonicDegree F (d - i))) ≃
      ((f : MonicDegree F d) × monicDivisors (f : F[X])) := by
  let forward : ((i : Fin (d + 1)) × (MonicDegree F i × MonicDegree F (d - i))) →
      ((f : MonicDegree F d) × monicDivisors (f : F[X])) := fun s ↦
    ⟨⟨s.2.1.val * s.2.2.val, s.2.1.prop.1.mul s.2.2.prop.1, by
      rw [Polynomial.natDegree_mul s.2.1.prop.1.ne_zero s.2.2.prop.1.ne_zero,
        s.2.1.prop.2, s.2.2.prop.2]
      exact Nat.add_sub_of_le (Nat.le_of_lt_succ s.1.isLt)⟩,
      s.2.1.val, s.2.1.prop.1, dvd_mul_right _ _⟩
  let backward : ((f : MonicDegree F d) × monicDivisors (f : F[X])) →
      ((i : Fin (d + 1)) × (MonicDegree F i × MonicDegree F (d - i))) := fun t ↦
    ⟨⟨t.2.val.natDegree, Nat.lt_succ_of_le (by
      exact (Polynomial.natDegree_le_of_dvd t.2.prop.2 t.1.prop.1.ne_zero).trans_eq
        t.1.prop.2)⟩,
      ⟨t.2.val, t.2.prop.1, rfl⟩,
      ⟨monicDivisorComplement t.1.prop.1 t.2,
        (monicDivisorComplement t.1.prop.1 t.2).prop.1, by
        have h := (natDegree_add_monicDivisorComplement t.1.prop.1 t.2).trans t.1.prop.2
        change (monicDivisorComplement t.1.prop.1 t.2).val.natDegree =
          d - t.2.val.natDegree
        omega⟩⟩
  refine ⟨forward, backward, ?_, ?_⟩
  · rintro ⟨⟨i, hi⟩, ⟨a, ha, hda⟩, ⟨b, hb, hdb⟩⟩
    dsimp at hda hdb
    subst i
    have hdiv : a * b / a = b :=
      (EuclideanDomain.div_eq_iff_eq_mul_of_dvd _ _ _ ha.ne_zero
        (dvd_mul_right a b)).mpr rfl
    dsimp [forward, backward, monicDivisorComplement, monicDivisors]
    simp only [hdiv]
  · intro t
    have hp : (forward (backward t)).1 = t.1 := by
      apply Subtype.ext
      exact mul_monicDivisorComplement t.1.prop.1 t.2
    apply Sigma.ext hp
    apply (Subtype.heq_iff_coe_eq (fun a ↦ by
      change (a.Monic ∧ a ∣ ((forward (backward t)).1 : F[X])) ↔
        (a.Monic ∧ a ∣ (t.1 : F[X]))
      rw [hp])).mpr
    rfl

@[simp]
theorem monicFactorPairsEquiv_apply_snd_val (d : ℕ)
    (s : (i : Fin (d + 1)) × (MonicDegree F i × MonicDegree F (d - i))) :
    ((monicFactorPairsEquiv d s).2 : F[X]) = (s.2.1 : F[X]) := rfl

variable [Finite F]

/-- Reindex the divisor sum in a monic degree stratum by the divisor degree. -/
theorem tsum_monicDegree_divisors (d : ℕ) (a : F[X] → ℤ) :
    (∑' f : MonicDegree F d, ∑' g : monicDivisors (f : F[X]), a g) =
      ∑ i ∈ Finset.range (d + 1),
        (∑' g : MonicDegree F i, a g) * (Nat.card F : ℤ) ^ (d - i) := by
  classical
  let : ∀ n : ℕ, Fintype (MonicDegree F n) := fun n ↦
    @Fintype.ofFinite _ (finiteMonicNatDegree (F := F) n)
  let : ∀ f : MonicDegree F d, Fintype (monicDivisors (f : F[X])) :=
    fun f ↦ (finite_monicDivisors f.prop.1.ne_zero).fintype
  have hcard (n : ℕ) : (Fintype.card (MonicDegree F n) : ℤ) = (Nat.card F : ℤ) ^ n := by
    rw [← Nat.card_eq_fintype_card, card_monic_natDegree, Nat.cast_pow]
  simp only [tsum_fintype]
  calc
    (∑ f : MonicDegree F d, ∑ g : monicDivisors (f : F[X]), a g) =
        ∑ t : (f : MonicDegree F d) × monicDivisors (f : F[X]), a t.2 :=
      by
        exact (Fintype.sum_sigma (fun t : (f : MonicDegree F d) ×
          monicDivisors (f : F[X]) ↦ a t.2)).symm
    _ = ∑ s : (i : Fin (d + 1)) × (MonicDegree F i × MonicDegree F (d - i)),
        a s.2.1 := by
      simpa only [monicFactorPairsEquiv_apply_snd_val] using
        ((monicFactorPairsEquiv (F := F) d).sum_comp (fun t ↦ a t.2)).symm
    _ = ∑ i : Fin (d + 1),
        (∑ g : MonicDegree F i, a g) * (Nat.card F : ℤ) ^ (d - i) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      rw [← Finset.mul_sum, mul_comm]
    _ = _ := by
      exact Fin.sum_univ_eq_sum_range
        (fun i : ℕ ↦ (∑ g : MonicDegree F i, a g) * (Nat.card F : ℤ) ^ (d - i)) (d + 1)

/-- Exact-degree Möbius sum. -/
noncomputable def moebiusDegreeSum (F : Type*) [Field F] [Finite F] (d : ℕ) : ℤ :=
  ∑' f : MonicDegree F d, moebius (f : F[X])

/-- The degree sums convolved with the monic polynomial counts give the unit sequence. -/
theorem moebiusDegreeSum_convolution (d : ℕ) :
    (∑ i ∈ Finset.range (d + 1), moebiusDegreeSum F i * (Nat.card F : ℤ) ^ (d - i)) =
      if d = 0 then 1 else 0 := by
  simp only [moebiusDegreeSum]
  rw [← tsum_monicDegree_divisors]
  have hm (f : MonicDegree F d) := tsum_moebius_monicDivisors f.prop.1
  simp_rw [hm]
  by_cases hd : d = 0
  · subst d
    let u : MonicDegree F 0 := ⟨1, Polynomial.monic_one, Polynomial.natDegree_one⟩
    have hu (f : MonicDegree F 0) : f = u := by
      apply Subtype.ext
      exact f.prop.1.natDegree_eq_zero.mp f.prop.2
    rw [tsum_eq_single u (fun f hf ↦ (hf (hu f)).elim)]
    simp [u]
  · have hne (f : MonicDegree F d) : (f : F[X]) ≠ 1 := by
      intro hf
      have h := f.prop.2
      rw [hf, Polynomial.natDegree_one] at h
      exact hd h.symm
    simp only [hne, ite_false, tsum_zero, hd]

/-- Degree-zero monic Möbius sum. -/
theorem moebiusDegreeSum_zero : moebiusDegreeSum F 0 = 1 := by
  simpa using moebiusDegreeSum_convolution (F := F) 0

/-- Each positive-degree value is recovered by subtracting consecutive convolutions. -/
theorem moebiusDegreeSum_succ (n : ℕ) :
    moebiusDegreeSum F (n + 1) = if n = 0 then -(Nat.card F : ℤ) else 0 := by
  have h := moebiusDegreeSum_convolution (F := F) (n + 1)
  rw [Finset.sum_range_succ] at h
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.add_eq_zero_iff,
    Nat.one_ne_zero, and_false, ite_false] at h
  have hsum :
      (∑ i ∈ Finset.range (n + 1), moebiusDegreeSum F i * (Nat.card F : ℤ) ^ (n + 1 - i)) =
        (if n = 0 then 1 else 0) * (Nat.card F : ℤ) := by
    calc
      _ = (∑ i ∈ Finset.range (n + 1),
          moebiusDegreeSum F i * (Nat.card F : ℤ) ^ (n - i)) * (Nat.card F : ℤ) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        have hexp : n + 1 - i = n - i + 1 := by
          have := Finset.mem_range.mp hi
          omega
        rw [hexp, pow_succ, mul_assoc]
      _ = _ := by rw [moebiusDegreeSum_convolution]
  rw [hsum] at h
  by_cases hn : n = 0 <;> simp only [hn, ite_true, ite_false, one_mul, zero_mul] at * <;> omega

/-- The exact monic degree sums are `1`, `-|F|`, and then zero. -/
theorem moebiusDegreeSum_eq (d : ℕ) :
    moebiusDegreeSum F d = if d = 0 then 1 else if d = 1 then -(Nat.card F : ℤ) else 0 := by
  cases d with
  | zero => simpa using (moebiusDegreeSum_zero (F := F))
  | succ n => simpa using (moebiusDegreeSum_succ (F := F) n)

end ChowlaAndTwinPrimeOverFqT
