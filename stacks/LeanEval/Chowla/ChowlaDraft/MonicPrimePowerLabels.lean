import Mathlib
import LeanEval.Chowla.ChallengeDeps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Injective prime-power labels for monic polynomials over an arbitrary field. -/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid Polynomial
open scoped BigOperators Classical

variable {F : Type*} [Field F]

/-- Attach a canonical monic prime and its positive multiplicity to each distinct normalized factor. -/
noncomputable def normalizedFactorLabelEmbedding (f : {f : F[X] // f.Monic}) :
    ↥(normalizedFactors f.val).toFinset ↪ (primes F) × ℕ+ where
  toFun P :=
    (⟨P.val, ((Polynomial.mem_normalizedFactors_iff f.property.ne_zero).mp
      (Multiset.mem_toFinset.mp P.property)).2.1,
      ((Polynomial.mem_normalizedFactors_iff f.property.ne_zero).mp
        (Multiset.mem_toFinset.mp P.property)).1⟩,
      ⟨(normalizedFactors f.val).count P.val,
        Multiset.count_pos.mpr (Multiset.mem_toFinset.mp P.property)⟩)
  inj' := by
    intro P Q h
    apply Subtype.ext
    exact congrArg (fun pe : (primes F) × ℕ+ => pe.1.val) h

/-- A finite set of prime-positive-exponent pairs, with exactly one pair per prime dividing `f`. -/
noncomputable def monicPrimePowerLabels (f : {f : F[X] // f.Monic}) :
    Finset ((primes F) × ℕ+) :=
  (normalizedFactors f.val).toFinset.attach.map (normalizedFactorLabelEmbedding f)

/-- Membership is exactly the normalized-factor multiplicity. Positive exponents exclude absent primes. -/
theorem mem_monicPrimePowerLabels_iff (f : {f : F[X] // f.Monic}) (P : primes F) (e : ℕ+) :
    (P, e) ∈ monicPrimePowerLabels f ↔ (normalizedFactors f.val).count P.val = (e : ℕ) := by
  constructor
  · intro h
    obtain ⟨Q, _, hQ⟩ := Finset.mem_map.mp h
    have hprime : Q.val = P.val := congrArg (fun pe : (primes F) × ℕ+ => pe.1.val) hQ
    have hcount : (normalizedFactors f.val).count Q.val = (e : ℕ) :=
      congrArg (fun pe : (primes F) × ℕ+ => (pe.2 : ℕ)) hQ
    rwa [hprime] at hcount
  · intro hcount
    have hP : P.val ∈ (normalizedFactors f.val).toFinset := by
      apply Multiset.mem_toFinset.mpr
      apply Multiset.count_pos.mp
      rw [hcount]
      exact e.property
    refine Finset.mem_map.mpr ⟨⟨P.val, hP⟩, Finset.mem_attach _ _, ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply PNat.coe_injective
      exact hcount

/-- No two labels of one monic polynomial have the same prime coordinate. -/
theorem injOn_fst_monicPrimePowerLabels (f : {f : F[X] // f.Monic}) :
    Set.InjOn Prod.fst (monicPrimePowerLabels f : Set ((primes F) × ℕ+)) := by
  intro a ha b hb hab
  apply Prod.ext hab
  apply PNat.coe_injective
  have ha' := (mem_monicPrimePowerLabels_iff f a.1 a.2).mp ha
  have hb' := (mem_monicPrimePowerLabels_iff f b.1 b.2).mp hb
  rw [← ha', ← hb', hab]

/-- Multiplying the prime powers reconstructs the original monic polynomial. -/
theorem prod_monicPrimePowerLabels (f : {f : F[X] // f.Monic}) :
    (∏ pe ∈ monicPrimePowerLabels f, pe.1.val ^ (pe.2 : ℕ)) = f.val := by
  rw [monicPrimePowerLabels, Finset.prod_map]
  change (∏ P ∈ (normalizedFactors f.val).toFinset.attach,
    P.val ^ (normalizedFactors f.val).count P.val) = f.val
  rw [Finset.prod_attach (normalizedFactors f.val).toFinset
    (fun P : F[X] => P ^ (normalizedFactors f.val).count P), ← Finset.prod_multiset_count,
    prod_normalizedFactors_eq f.property.ne_zero, f.property.normalize_eq_self]

/-- The prime-power finite-set labeling is injective on monic polynomials. -/
theorem monicPrimePowerLabels_injective :
    Function.Injective (monicPrimePowerLabels (F := F)) := by
  intro f g h
  apply Subtype.ext
  rw [← prod_monicPrimePowerLabels f, ← prod_monicPrimePowerLabels g, h]

/-- The multiplicity-weighted prime degrees add to the original degree. -/
theorem sum_monicPrimePowerLabels_degree (f : {f : F[X] // f.Monic}) :
    (∑ pe ∈ monicPrimePowerLabels f, (pe.2 : ℕ) * pe.1.val.natDegree) = f.val.natDegree := by
  calc
    _ = ∑ pe ∈ monicPrimePowerLabels f, (pe.1.val ^ (pe.2 : ℕ)).natDegree := by
      apply Finset.sum_congr rfl
      intro pe _
      exact (natDegree_pow pe.1.val (pe.2 : ℕ)).symm
    _ = (∏ pe ∈ monicPrimePowerLabels f, pe.1.val ^ (pe.2 : ℕ)).natDegree :=
      (natDegree_prod_of_monic (monicPrimePowerLabels f)
        (fun pe : (primes F) × ℕ+ => pe.1.val ^ (pe.2 : ℕ))
        (fun pe _ => pe.1.property.1.pow (pe.2 : ℕ))).symm
    _ = f.val.natDegree := congrArg Polynomial.natDegree (prod_monicPrimePowerLabels f)

/-- The monic unit has no prime-power labels. -/
@[simp] theorem monicPrimePowerLabels_one :
    monicPrimePowerLabels (F := F) ⟨1, monic_one⟩ = ∅ := by
  simp [monicPrimePowerLabels]

end ChowlaAndTwinPrimeOverFqT
