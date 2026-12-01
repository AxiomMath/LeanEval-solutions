module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic.Group

@[expose] public section

/-! Literal fibre intersections and original degree kernels in semidirect products. -/

namespace Submission.SemidirectFibreIntersection

noncomputable section

variable {N A : Type*} [Group N] [Group A] {φ : A →* MulAut N}

/-- The intersection with the embedded fibre, as a subgroup of that fibre. -/
def fibreSubgroup (K : Subgroup (N ⋊[φ] A)) : Subgroup N :=
  K.comap SemidirectProduct.inl

/-- The original kernel of the restricted projection is the literal fibre intersection. -/
def kernelEquivFibreSubgroup (K : Subgroup (N ⋊[φ] A)) :
    (SemidirectProduct.rightHom.comp K.subtype).ker ≃* fibreSubgroup K where
  toFun x := ⟨x.1.1.left, by
    change SemidirectProduct.inl x.1.1.left ∈ K
    have hr : x.1.1.right = 1 := x.property
    have heq : SemidirectProduct.inl x.1.1.left = x.1.1 := by
      apply SemidirectProduct.ext
      · rfl
      · exact hr.symm
    rw [heq]
    exact x.1.property⟩
  invFun x := ⟨⟨SemidirectProduct.inl x.1, x.property⟩, by simp⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply SemidirectProduct.ext
    · rfl
    · exact x.property.symm
  right_inv x := rfl
  map_mul' x y := by
    apply Subtype.ext
    change x.1.1.left * φ x.1.1.right y.1.1.left = x.1.1.left * y.1.1.left
    have hr : x.1.1.right = 1 := x.property
    rw [hr, map_one, MulAut.one_apply]

/-- Conjugation by an element of the total group, restricted to its fibre. -/
def fibreConjugation (s : N ⋊[φ] A) : MulAut N :=
  MulAut.conj s.left * φ s.right

theorem inl_fibreConjugation (s : N ⋊[φ] A) (x : N) :
    SemidirectProduct.inl (fibreConjugation s x) =
      s * SemidirectProduct.inl x * s⁻¹ := by
  change SemidirectProduct.inl (s.left * φ s.right x * s.left⁻¹) = _
  rw [map_mul, map_mul, map_inv, SemidirectProduct.inl_aut]
  calc
    _ = (SemidirectProduct.inl s.left * SemidirectProduct.inr s.right) *
        SemidirectProduct.inl x *
        (SemidirectProduct.inl s.left * SemidirectProduct.inr s.right)⁻¹ := by
      rw [map_inv]
      group
    _ = _ := by rw [SemidirectProduct.inl_left_mul_inr_right]

/-- Every subgroup's fibre intersection is invariant under conjugation by
any of its elements. The equality is stronger than forward invariance. -/
theorem fibreSubgroup_map_fibreConjugation
    (K : Subgroup (N ⋊[φ] A)) (s : N ⋊[φ] A) (hs : s ∈ K) :
    (fibreSubgroup K).map (fibreConjugation s).toMonoidHom = fibreSubgroup K := by
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    change SemidirectProduct.inl (fibreConjugation s x) ∈ K
    rw [inl_fibreConjugation]
    exact K.mul_mem (K.mul_mem hs hx) (K.inv_mem hs)
  · intro x hx
    have hinv : SemidirectProduct.inl ((fibreConjugation s).symm x) =
        s⁻¹ * SemidirectProduct.inl x * s := by
      have h := inl_fibreConjugation s ((fibreConjugation s).symm x)
      rw [MulEquiv.apply_symm_apply] at h
      calc
        _ = s⁻¹ * (s * SemidirectProduct.inl ((fibreConjugation s).symm x) * s⁻¹) * s := by group
        _ = _ := by rw [← h]
    refine ⟨(fibreConjugation s).symm x, ?_, (fibreConjugation s).apply_symm_apply x⟩
    change SemidirectProduct.inl ((fibreConjugation s).symm x) ∈ K
    rw [hinv]
    exact K.mul_mem (K.mul_mem (K.inv_mem hs) hx) hs

/-- Finite generation transfers from the original restricted kernel. -/
theorem fibreSubgroup_fg_of_kernel_fg (K : Subgroup (N ⋊[φ] A))
    [Group.FG (SemidirectProduct.rightHom.comp K.subtype).ker] :
    Group.FG (fibreSubgroup K) :=
  Group.fg_of_surjective (f := (kernelEquivFibreSubgroup K).toMonoidHom)
    (kernelEquivFibreSubgroup K).surjective

/-- Noncyclicity transfers from the original restricted kernel. -/
theorem fibreSubgroup_not_isCyclic_of_kernel_not_isCyclic
    (K : Subgroup (N ⋊[φ] A))
    (h : ¬ IsCyclic (SemidirectProduct.rightHom.comp K.subtype).ker) :
    ¬ IsCyclic (fibreSubgroup K) := by
  intro hc
  let : IsCyclic (fibreSubgroup K) := hc
  exact h (isCyclic_of_surjective (kernelEquivFibreSubgroup K).symm.toMonoidHom
    (kernelEquivFibreSubgroup K).symm.surjective)

end

end Submission.SemidirectFibreIntersection
