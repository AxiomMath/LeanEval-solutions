module

public import LeanEval.Ore.Sporadic.ONan.K.Abs2
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-!
# O'Nan, class certificate of `L3(7):2`: passing to a quotient action on blocks
-/

public section

namespace CFSG.LeanEval.Ore.ONK

open Equiv Pointwise

variable {G L : Type*} [Group G] [MulAction G L] {n N : ℕ}

/-- the block `j`: the image of the fibre of `β` over `j` -/
@[expose] def blockSet (ℓ : Fin n → L) (β : Fin n → Fin N) (j : Fin N) : Set L :=
  ℓ '' (β ⁻¹' {j})

theorem blockSet_inj {ℓ : Fin n → L} (hℓ : Function.Injective ℓ) {β : Fin n → Fin N}
    (hβ : Function.Surjective β) : Function.Injective (blockSet ℓ β) := by
  intro j j' h
  obtain ⟨i, rfl⟩ := hβ j
  have : ℓ i ∈ blockSet ℓ β (β i) := ⟨i, Set.mem_singleton _, rfl⟩
  rw [h] at this
  obtain ⟨i', hi', he⟩ := this
  have := hℓ he
  subst this
  exact Set.mem_singleton_iff.1 hi'

theorem smul_blockSet {ℓ : Fin n → L} {β : Fin n → Fin N} {a : G} {A : Perm (Fin n)}
    {A' : Perm (Fin N)} (ha : ∀ i, a • ℓ i = ℓ (A i)) (hβ : ∀ i, β (A i) = A' (β i)) (j : Fin N) :
    a • blockSet ℓ β j = blockSet ℓ β (A' j) := by
  unfold blockSet
  rw [← Set.image_smul, Set.image_image]
  have e : (fun i => a • ℓ i) = fun i => ℓ (A i) := funext ha
  rw [e, ← Set.image_image ℓ A]
  congr 1
  ext i'
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [hβ, hi]
  · intro h
    refine ⟨A.symm i', ?_, by simp⟩
    have := hβ (A.symm i')
    rw [Equiv.apply_symm_apply] at this
    rw [this] at h
    exact A'.injective h

end CFSG.LeanEval.Ore.ONK
