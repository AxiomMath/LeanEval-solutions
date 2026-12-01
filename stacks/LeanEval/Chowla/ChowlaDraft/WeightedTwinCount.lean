import Mathlib
import LeanEval.Chowla.ChowlaDraft.Definitions
import LeanEval.Chowla.ChowlaDraft.PrimePowerCount
import LeanEval.Chowla.ChowlaDraft.ShiftNormalization
import LeanEval.Chowla.ChowlaDraft.VonMangoldt

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Removing von Mangoldt weights with the proper-prime-power error. -/

namespace Submission.ChowlaAndTwinPrimeOverFqT

open _root_.ChowlaAndTwinPrimeOverFqT
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F]

/-- The natural-valued von Mangoldt-weighted twin count in a monic degree stratum. -/
noncomputable def weightedTwinCount (d : ℕ) (h : F[X]) : ℕ :=
  ∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d},
    vonMangoldt (f : F[X]) * vonMangoldt ((f : F[X]) + h)

/-- A monic nonprime with nonzero von Mangoldt weight is a proper power. -/
theorem mem_properMonicPowers_of_weight {d : ℕ} {f : F[X]} (hf : f.Monic)
    (hd : f.natDegree = d) (hΛ : vonMangoldt f ≠ 0) (hirr : ¬Irreducible f) :
    f ∈ properMonicPowers F d := by
  obtain ⟨P, m, hP, hp, hm, hpow⟩ := exists_prime_pow_of_vonMangoldt_ne_zero hf hΛ
  refine ⟨P, m, hP, ?_, ?_, hpow, hd⟩
  · exact Nat.pos_of_ne_zero ((not_congr hP.natDegree_eq_zero).mpr hp.ne_one)
  · have hm1 : m ≠ 1 := by
      intro he
      apply hirr
      have heq : f = P := by simpa only [he, pow_one] using hpow
      rw [heq]
      exact hp
    omega

/-- A prime has von Mangoldt weight equal to its degree. -/
theorem vonMangoldt_of_mem_primes {f : F[X]} (hf : f ∈ primes F) :
    vonMangoldt f = f.natDegree := by
  simpa only [pow_one] using vonMangoldt_prime_pow hf.1 hf.2 (m := 1) (by omega)

/-- Pointwise comparison: only a proper-power event can contribute an extra weight. -/
theorem weightedTwinTerm_bounds {d : ℕ} (h : F[X]) (hh : h.degree < d)
    (f : {f : F[X] // f.Monic ∧ f.natDegree = d}) :
    (if (f : F[X]) ∈ primes F ∧ (f : F[X]) + h ∈ primes F then d ^ 2 else 0) ≤
        vonMangoldt (f : F[X]) * vonMangoldt ((f : F[X]) + h) ∧
    vonMangoldt (f : F[X]) * vonMangoldt ((f : F[X]) + h) ≤
      (if (f : F[X]) ∈ primes F ∧ (f : F[X]) + h ∈ primes F then d ^ 2 else 0) +
      (if (f : F[X]) ∈ properMonicPowers F d then d ^ 2 else 0) +
      (if (f : F[X]) + h ∈ properMonicPowers F d then d ^ 2 else 0) := by
  have hg := (monicDegreeTranslateEquiv d h hh f).prop
  change ((f : F[X]) + h).Monic ∧ ((f : F[X]) + h).natDegree = d at hg
  have hw : vonMangoldt (f : F[X]) * vonMangoldt ((f : F[X]) + h) ≤ d ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul ((vonMangoldt_le_natDegree _).trans_eq f.prop.2)
      ((vonMangoldt_le_natDegree _).trans_eq hg.2)
  by_cases hp : (f : F[X]) ∈ primes F ∧ (f : F[X]) + h ∈ primes F
  · have he : vonMangoldt (f : F[X]) * vonMangoldt ((f : F[X]) + h) = d ^ 2 := by
      rw [vonMangoldt_of_mem_primes hp.1, vonMangoldt_of_mem_primes hp.2,
        f.prop.2, hg.2, pow_two]
    simp only [hp, and_self, ite_true, he]
    omega
  · simp only [hp, ite_false, zero_le, true_and, zero_add]
    by_cases hzero : vonMangoldt (f : F[X]) * vonMangoldt ((f : F[X]) + h) = 0
    · simp [hzero]
    have hfΛ : vonMangoldt (f : F[X]) ≠ 0 := (mul_ne_zero_iff.mp hzero).1
    have hgΛ : vonMangoldt ((f : F[X]) + h) ≠ 0 := (mul_ne_zero_iff.mp hzero).2
    by_cases hfi : Irreducible (f : F[X])
    · have hgi : ¬Irreducible ((f : F[X]) + h) := fun hi ↦ hp ⟨⟨f.prop.1, hfi⟩, hg.1, hi⟩
      have hproper := mem_properMonicPowers_of_weight hg.1 hg.2 hgΛ hgi
      simp only [hproper, ite_true]
      omega
    · have hproper := mem_properMonicPowers_of_weight f.prop.1 f.prop.2 hfΛ hfi
      simp only [hproper, ite_true]
      omega

/-- A constant indicator summed over a finite type counts its support. -/
theorem tsum_const_indicator_eq_ncard {α : Type*} [Finite α] (s : Set α) (c : ℕ) :
    (∑' x : α, if x ∈ s then c else 0) = s.ncard * c := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite s
  have h := (tsum_subtype s (fun _ : α ↦ c)).symm
  simpa only [Set.indicator, tsum_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.cast_id] using h

variable [Finite F]

/-- Indicators on a monic degree carrier count the corresponding polynomial set. -/
theorem tsum_monicDegree_indicator (d : ℕ) (s : Set F[X]) (c : ℕ) :
    (∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d}, if (f : F[X]) ∈ s then c else 0) =
      (s ∩ {f : F[X] | f.Monic ∧ f.natDegree = d}).ncard * c := by
  have he := tsum_const_indicator_eq_ncard
    {f : {f : F[X] // f.Monic ∧ f.natDegree = d} | (f : F[X]) ∈ s} c
  simpa only [Set.mem_ofPred_eq, Set.ncard_subtype] using he

/-- Removing von Mangoldt weights costs at most the two proper-power exceptional sets. -/
theorem weightedTwinCount_bounds (d : ℕ) (h : F[X]) (hh : h.degree < d) :
    d ^ 2 * twinCount d h ≤ weightedTwinCount d h ∧
    weightedTwinCount d h ≤ d ^ 2 * twinCount d h + 2 * d ^ 3 * Nat.card F ^ (d / 2) := by
  classical
  let A := {f : F[X] // f.Monic ∧ f.natDegree = d}
  let : Fintype A := @Fintype.ofFinite _ (finiteMonicNatDegree (F := F) d)
  have hgood : (∑ f : A, if (f : F[X]) ∈ primes F ∧ (f : F[X]) + h ∈ primes F
      then d ^ 2 else 0) = twinCount d h * d ^ 2 := by
    have he : ({f : F[X] | f ∈ primes F ∧ f + h ∈ primes F} ∩
        {f : F[X] | f.Monic ∧ f.natDegree = d}) =
        {f : F[X] | f.natDegree = d ∧ f ∈ primes F ∧ f + h ∈ primes F} := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, primes]
      tauto
    have hcount :=
      tsum_monicDegree_indicator d {f : F[X] | f ∈ primes F ∧ f + h ∈ primes F} (d ^ 2)
    rw [tsum_fintype, he] at hcount
    change _ = twinCount d h * d ^ 2 at hcount
    refine Eq.trans ?_ hcount
    apply Finset.sum_congr rfl
    intro f _
    by_cases hp : (f : F[X]) ∈ primes F ∧ (f : F[X]) + h ∈ primes F
    · simp [hp]
    · simp [hp]
  have hbad : (∑ f : A, if (f : F[X]) ∈ properMonicPowers F d then d ^ 2 else 0) =
      (properMonicPowers F d).ncard * d ^ 2 := by
    have he : properMonicPowers F d ∩ {f : F[X] | f.Monic ∧ f.natDegree = d} =
        properMonicPowers F d := by
      apply Set.inter_eq_left.mpr
      rintro f ⟨g, m, hg, _, _, hpow, hd⟩
      exact ⟨hpow.symm ▸ hg.pow m, hd⟩
    simpa only [tsum_fintype, he] using tsum_monicDegree_indicator d (properMonicPowers F d) (d ^ 2)
  have hshift : (∑ f : A, if (f : F[X]) + h ∈ properMonicPowers F d then d ^ 2 else 0) =
      (properMonicPowers F d).ncard * d ^ 2 := by
    calc
      _ = ∑ f : A, if (f : F[X]) ∈ properMonicPowers F d then d ^ 2 else 0 :=
        (monicDegreeTranslateEquiv d h hh).sum_comp
          (fun f ↦ if (f : F[X]) ∈ properMonicPowers F d then d ^ 2 else 0)
      _ = _ := hbad
  have hlo := Finset.sum_le_sum (s := (Finset.univ : Finset A))
    (fun f _ ↦ (weightedTwinTerm_bounds h hh f).1)
  have hup := Finset.sum_le_sum (s := (Finset.univ : Finset A))
    (fun f _ ↦ (weightedTwinTerm_bounds h hh f).2)
  simp only [Finset.sum_add_distrib, hgood, hbad, hshift] at hlo hup
  have hproper := Nat.mul_le_mul_right (d ^ 2) (ncard_properMonicPowers_le (F := F) d)
  rw [weightedTwinCount, tsum_fintype]
  constructor
  · simpa only [mul_comm] using hlo
  · calc
      _ ≤ twinCount d h * d ^ 2 + (properMonicPowers F d).ncard * d ^ 2 +
          (properMonicPowers F d).ncard * d ^ 2 := hup
      _ ≤ twinCount d h * d ^ 2 + (d * Nat.card F ^ (d / 2)) * d ^ 2 +
          (d * Nat.card F ^ (d / 2)) * d ^ 2 :=
        Nat.add_le_add (Nat.add_le_add_left hproper _) hproper
      _ = d ^ 2 * twinCount d h + 2 * d ^ 3 * Nat.card F ^ (d / 2) := by ring

end Submission.ChowlaAndTwinPrimeOverFqT
