module

public import Mathlib.GroupTheory.Index

@[expose] public section

/-! Finite index from the image and the intersection with a homomorphism kernel. -/

namespace Submission.SubgroupExtensionIndex

open QuotientGroup

variable {G A : Type*} [Group G] [Group A]

/-- A subgroup has finite index if both its image and its intersection with
an ambient homomorphism kernel have finite index in their respective groups. -/
theorem finiteIndex_of_image_and_kernel
    (f : G →* A) (K : Subgroup G)
    [(K.map f).FiniteIndex] [(K.comap f.ker.subtype).FiniteIndex] :
    K.FiniteIndex := by
  let P : Subgroup G := (K.map f).comap f
  have hKP : K ≤ P := by
    intro k hk
    exact ⟨k, hk, rfl⟩
  let i : f.ker →* P :=
    { toFun := fun x => ⟨x, by
        change f x ∈ K.map f
        rw [x.property]
        exact (K.map f).one_mem⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let q : (f.ker ⧸ K.comap f.ker.subtype) → (P ⧸ K.subgroupOf P) :=
    Quotient.map' i (by
      intro x y hxy
      rw [QuotientGroup.leftRel_apply] at hxy ⊢
      change (x : G)⁻¹ * y ∈ K at hxy
      change ((i x : P) : G)⁻¹ * (i y : P) ∈ K
      exact hxy)
  have hq : Function.Surjective q := by
    intro z
    induction z using Quotient.inductionOn with | h p =>
    obtain ⟨k, hk, hfk⟩ := p.property
    have hn : p.1 * k⁻¹ ∈ f.ker := by
      change f (p.1 * k⁻¹) = 1
      simp only [map_mul, map_inv, hfk, mul_inv_cancel]
    refine ⟨QuotientGroup.mk (⟨p.1 * k⁻¹, hn⟩ : f.ker), ?_⟩
    change QuotientGroup.mk (i ⟨p.1 * k⁻¹, hn⟩) = QuotientGroup.mk p
    apply QuotientGroup.eq.mpr
    change (p.1 * k⁻¹)⁻¹ * p.1 ∈ K
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, SetLike.mem_coe] using hk
  let : Finite (P ⧸ K.subgroupOf P) := Finite.of_surjective q hq
  have hrel : K.relIndex P ≠ 0 :=
    (Subgroup.finiteIndex_of_finite_quotient (H := K.subgroupOf P)).index_ne_zero
  have hP : P.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  exact ⟨by rw [← Subgroup.relIndex_mul_index hKP]; exact mul_ne_zero hrel hP⟩

/-- The kernel may be parametrized by any surjective map onto it; this is
convenient for the canonical fibre inclusion of a semidirect product. -/
theorem finiteIndex_of_image_and_exact_kernel
    {N : Type*} [Group N] (i : N →* G) (f : G →* A)
    (hexact : i.range = f.ker) (K : Subgroup G)
    [(K.map f).FiniteIndex] [(K.comap i).FiniteIndex] : K.FiniteIndex := by
  let j : N →* f.ker := i.codRestrict f.ker (fun x => by
    rw [← hexact]
    exact ⟨x, rfl⟩)
  have hj : Function.Surjective j := by
    intro y
    have hy : y.1 ∈ i.range := hexact.symm ▸ y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  have hcomp : (K.comap f.ker.subtype).comap j = K.comap i := rfl
  have heq := Subgroup.index_comap_of_surjective (K.comap f.ker.subtype) (f := j) hj
  rw [hcomp] at heq
  let : (K.comap f.ker.subtype).FiniteIndex :=
    ⟨heq ▸ Subgroup.FiniteIndex.index_ne_zero (H := K.comap i)⟩
  exact finiteIndex_of_image_and_kernel f K

end Submission.SubgroupExtensionIndex
