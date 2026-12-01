module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryRowSpaceCRT
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomTensor
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTopRows

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryTensorLaws
open Complex CharacterCRT BoundaryRowSpace

/-- The literal CRT tensor preserves all original boundary laws, including nonunit scalar action. -/
theorem mem {m n : ℕ} (h : m.Coprime n) (χ ψ : DirichletCharacter ℂ (m*n))
    (A : ZMod m×ZMod m→ℂ) (B : ZMod n×ZMod n→ℂ)
    (hA : A∈space (leftFactor (ZMod.chineseRemainder h) χ) (leftFactor (ZMod.chineseRemainder h) ψ))
    (hB : B∈space (rightFactor (ZMod.chineseRemainder h) χ) (rightFactor (ZMod.chineseRemainder h) ψ)) :
    BoundaryAtomTensor.value h A B∈space χ ψ := by
  let e := ZMod.chineseRemainder h
  refine ⟨?_,?_,?_⟩
  · intro c d b
    simp only [BoundaryAtomTensor.value,map_add,map_mul,Prod.fst_add,Prod.snd_add,
      Prod.fst_mul,Prod.snd_mul,hA.1,hB.1]
  · intro u c d
    let u₁ : (ZMod m)ˣ := Units.map ((RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom).toMonoidHom u
    let u₂ : (ZMod n)ˣ := Units.map ((RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom).toMonoidHom u
    simp only [BoundaryAtomTensor.value,map_mul,Prod.fst_mul,Prod.snd_mul]
    change A ((u₁⁻¹:(ZMod m)ˣ)*(e c).1,(u₁:ZMod m)*(e d).1)*
      B ((u₂⁻¹:(ZMod n)ˣ)*(e c).2,(u₂:ZMod n)*(e d).2)=_
    rw [hA.2.1,hB.2.1]
    have H := factorization e ((χ⁻¹)^2) (u:ZMod (m*n))
    rw [BoundaryCRTSlice.inverse_square,BoundaryCRTRight.inverse_square] at H
    change ((χ⁻¹)^2) (u:ZMod (m*n))=
      (((leftFactor e χ)⁻¹)^2) (u₁:ZMod m)*(((rightFactor e χ)⁻¹)^2) (u₂:ZMod n) at H
    rw [H]
    ring
  · intro a c d
    simp only [BoundaryAtomTensor.value,map_mul,Prod.fst_mul,Prod.snd_mul,hA.2.2,hB.2.2]
    rw [factorization e ψ a]
    ring

/-- Genuine primitive finite top-row support is preserved under the same CRT tensor. -/
theorem primitive {m n : ℕ} (h : m.Coprime n)
    (A : ZMod m×ZMod m→ℂ) (B : ZMod n×ZMod n→ℂ)
    (hA : ∀ c d,A (c,d)≠0→Nonempty (FiniteTopRows.Row c d))
    (hB : ∀ c d,B (c,d)≠0→Nonempty (FiniteTopRows.Row c d))
    (c d : ZMod (m*n)) (hr : BoundaryAtomTensor.value h A B (c,d)≠0) :
    Nonempty (FiniteTopRows.Row c d) := by
  let e := ZMod.chineseRemainder h
  have ha : A ((e c).1,(e d).1)≠0 := (mul_ne_zero_iff.mp hr).1
  have hb : B ((e c).2,(e d).2)≠0 := (mul_ne_zero_iff.mp hr).2
  obtain ⟨a⟩ := hA _ _ ha
  obtain ⟨b⟩ := hB _ _ hb
  refine ⟨⟨(e.symm (a.val.1,b.val.1),e.symm (a.val.2,b.val.2)),?_⟩⟩
  apply e.injective
  simp only [map_sub,map_mul,map_one,e.apply_symm_apply,Prod.ext_iff,
    Prod.fst_sub,Prod.snd_sub,Prod.fst_mul,Prod.snd_mul,Prod.fst_one,Prod.snd_one]
  exact ⟨a.property,b.property⟩

end DirichletWeylBound.BoundaryTensorLaws
