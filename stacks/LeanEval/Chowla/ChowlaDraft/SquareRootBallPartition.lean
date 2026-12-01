module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.MonicDivisors
public import LeanEval.Chowla.ChowlaDraft.ProgressionBall

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Partitioning degree balls into residue classes

Finiteness of affine polynomial degree balls over a finite field, and a cardinality bound for a degree ball partitioned into finitely many large-modulus residue classes with uniformly bounded fibers.
-/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial BigOperators

/-- A finite partition with uniformly bounded fibers bounds the whole carrier. -/
theorem card_le_card_mul_of_fiber_le {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (C : ℕ) (hf : ∀ b, Nat.card {a : α // f a = b} ≤ C) :
    Nat.card α ≤ Nat.card β * C := by
  classical
  let := Fintype.ofFinite β
  calc
    Nat.card α = Nat.card (Σ b : β, {a : α // f a = b}) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = ∑ b : β, Nat.card {a : α // f a = b} := Nat.card_sigma
    _ ≤ ∑ _b : β, C := Finset.sum_le_sum (fun b _ ↦ hf b)
    _ = Nat.card β * C := by simp [Nat.card_eq_fintype_card]

variable {F : Type*} [Field F] [Finite F]

/-- Any subfamily of an affine polynomial degree ball is finite. -/
theorem finite_degreeBall_subtype (K : ℕ) (b : F[X]) (R : F[X] → Prop) :
    Finite {B : F[X] // (B - b).degree < K ∧ R B} := by
  let : Finite (Polynomial.degreeLT F K) :=
    Finite.of_equiv (Fin K → F) (Polynomial.degreeLTEquiv F K).toEquiv.symm
  let φ : {B : F[X] // (B - b).degree < K ∧ R B} → Polynomial.degreeLT F K :=
    fun B ↦ ⟨(B : F[X]) - b, Polynomial.mem_degreeLT.mpr B.prop.1⟩
  apply Finite.of_injective φ
  intro B C h
  apply Subtype.ext
  exact sub_left_injective (congrArg (fun z : Polynomial.degreeLT F K ↦ (z : F[X])) h)

/-- An affine polynomial degree ball over a finite field is finite. -/
theorem finite_degree_ball (K : ℕ) (b : F[X]) :
    Set.Finite {B : F[X] | (B - b).degree < K} := by
  have h : Set.Finite {B : F[X] | (B - b).degree < K ∧ True} :=
    Set.finite_coe_iff.mp (finite_degreeBall_subtype K b (fun _ ↦ True))
  simpa only [and_true] using h

/-- A degree ball partitioned into a finite number of large-modulus residue classes
has the expected cardinality bound. -/
theorem card_degreeBall_partition_le {ι : Type*} [Finite ι]
    (K n : ℕ) (b : F[X]) (R : F[X] → Prop)
    (classify : {B : F[X] // (B - b).degree < K ∧ R B} → ι)
    (M : ι → F[X]) (hM : ∀ i, M i ≠ 0) (hdeg : ∀ i, n ≤ (M i).natDegree)
    (hpair : ∀ (i : ι) (B C : {B : F[X] // (B - b).degree < K ∧ R B}),
      classify B = i → classify C = i → M i ∣ (B : F[X]) - C) :
    Nat.card {B : F[X] // (B - b).degree < K ∧ R B} ≤
      Nat.card ι * Nat.card F ^ (K - n) := by
  classical
  let S := {B : F[X] // (B - b).degree < K ∧ R B}
  let : Finite S := finite_degreeBall_subtype K b R
  apply card_le_card_mul_of_fiber_le classify (Nat.card F ^ (K - n))
  intro i
  let T := {B : S // classify B = i}
  by_cases hT : Nonempty T
  · obtain ⟨C⟩ := hT
    let U := {B : F[X] // (B - b).degree < K ∧ M i ∣ B - (C.val : F[X])}
    let : Finite U := finite_degreeBall_subtype K b (fun B ↦ M i ∣ B - (C.val : F[X]))
    let φ : T → U := fun B ↦ ⟨(B.val : F[X]), B.val.prop.1,
      hpair i B.val C.val B.prop C.prop⟩
    have hinj : Function.Injective φ := by
      intro B C h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : U ↦ (z : F[X])) h
    calc
      Nat.card T ≤ Nat.card U := Nat.card_le_card_of_injective φ hinj
      _ ≤ Nat.card F ^ (K - (M i).natDegree) :=
        card_progression_ball_le K (C.val : F[X]) b (M i) (hM i)
      _ ≤ Nat.card F ^ (K - n) :=
        Nat.pow_le_pow_right (Nat.card_pos : 0 < Nat.card F) (Nat.sub_le_sub_left (hdeg i) K)
  · have : IsEmpty T := not_nonempty_iff.mp hT
    change Nat.card T ≤ _
    simp

end ChowlaAndTwinPrimeOverFqT
