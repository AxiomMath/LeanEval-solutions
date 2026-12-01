module

public import LeanEval.DirichletWeyl.WeylBoundDraft.InducingPairCRT
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryScalarProjection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryCharacterCRTProduct
open Complex CharacterCRT BoundaryScalarProjection
variable {m n : ℕ}

/-- Genuine CRT product character, including its required zero values at every nonunit. -/
def character (e : ZMod (m*n)≃+*ZMod m×ZMod n)
    (ψ : DirichletCharacter ℂ m) (φ : DirichletCharacter ℂ n) : DirichletCharacter ℂ (m*n) where
  toFun a := ψ (e a).1*φ (e a).2
  map_one' := by simp only [map_one,Prod.fst_one,Prod.snd_one,mul_one]
  map_mul' a b := by simp only [map_mul,Prod.fst_mul,Prod.snd_mul];ring
  map_nonunit' a ha := by
    by_cases hψ : IsUnit (e a).1
    · have hφ : ¬IsUnit (e a).2 := by
        intro h
        have hh := (Prod.isUnit_iff.mpr ⟨hψ,h⟩).map e.symm
        exact ha (by simpa only [e.symm_apply_apply] using hh)
      rw [φ.map_nonunit hφ,mul_zero]
    · rw [ψ.map_nonunit hψ,zero_mul]

lemma character_apply (e : ZMod (m*n)≃+*ZMod m×ZMod n)
    (ψ : DirichletCharacter ℂ m) (φ : DirichletCharacter ℂ n) (a : ZMod (m*n)) :
    character e ψ φ a=ψ (e a).1*φ (e a).2 := rfl

lemma leftFactor_character (e : ZMod (m*n)≃+*ZMod m×ZMod n)
    (ψ : DirichletCharacter ℂ m) (φ : DirichletCharacter ℂ n) :
    leftFactor e (character e ψ φ)=ψ := by
  apply MulChar.ext'
  intro a
  change ψ (e (e.symm (a,1))).1*φ (e (e.symm (a,1))).2=ψ a
  rw [e.apply_symm_apply,map_one,mul_one]

lemma rightFactor_character (e : ZMod (m*n)≃+*ZMod m×ZMod n)
    (ψ : DirichletCharacter ℂ m) (φ : DirichletCharacter ℂ n) :
    rightFactor e (character e ψ φ)=φ := by
  apply MulChar.ext'
  intro a
  change ψ (e (e.symm (1,a))).1*φ (e (e.symm (1,a))).2=φ a
  rw [e.apply_symm_apply,map_one,one_mul]

lemma admissible [NeZero m] [NeZero n] (h : m.Coprime n) (χ : DirichletCharacter ℂ (m*n))
    (ψ : DirichletCharacter ℂ m) (φ : DirichletCharacter ℂ n)
    (hψ : InducingPairData.Admissible (leftFactor (ZMod.chineseRemainder h) χ) ψ)
    (hφ : InducingPairData.Admissible (rightFactor (ZMod.chineseRemainder h) χ) φ) :
    InducingPairData.Admissible χ (character (ZMod.chineseRemainder h) ψ φ) := by
  apply InducingPairCRT.assemble h
  · simpa only [leftFactor_character] using hψ
  · simpa only [rightFactor_character] using hφ

lemma tensor_character [NeZero m] [NeZero n] (e : ZMod (m*n)≃+*ZMod m×ZMod n)
    (ψ : DirichletCharacter ℂ m) (φ : DirichletCharacter ℂ n)
    (A : ZMod m×ZMod m→ℂ) (B : ZMod n×ZMod n→ℂ)
    (hA : HasCharacter ψ A) (hB : HasCharacter φ B) :
    HasCharacter (character e ψ φ)
      (fun cd=>A ((e cd.1).1,(e cd.2).1)*B ((e cd.1).2,(e cd.2).2)) := by
  intro u c d
  let u₁ : (ZMod m)ˣ := Units.map ((RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom).toMonoidHom u
  let u₂ : (ZMod n)ˣ := Units.map ((RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom).toMonoidHom u
  change A ((e ((u:ZMod (m*n))*c)).1,(e ((u:ZMod (m*n))*d)).1)*
    B ((e ((u:ZMod (m*n))*c)).2,(e ((u:ZMod (m*n))*d)).2)=_
  simp only [map_mul,Prod.fst_mul,Prod.snd_mul]
  change A ((u₁:ZMod m)*(e c).1,(u₁:ZMod m)*(e d).1)*
    B ((u₂:ZMod n)*(e c).2,(u₂:ZMod n)*(e d).2)=_
  rw [hA,hB,character_apply]
  change (ψ u₁*A ((e c).1,(e d).1))*(φ u₂*B ((e c).2,(e d).2))=
    (ψ u₁*φ u₂)*(A ((e c).1,(e d).1)*B ((e c).2,(e d).2))
  ring

end DirichletWeylBound.BoundaryCharacterCRTProduct
