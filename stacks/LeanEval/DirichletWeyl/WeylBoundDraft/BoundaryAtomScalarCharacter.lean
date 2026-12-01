module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomScalarLocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCharacterCRTProduct

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryAtomScalarCharacter
open Complex BoundaryAtomData BoundaryScalarProjection BoundaryAtomScalarLocal

lemma level_pos {q : ℕ} {χ : DirichletCharacter ℂ q} {K : ZMod q×ZMod q→ℂ}
    (hK : Atom q χ K) : 0<q := by
  induction hK with
  | one => exact Nat.zero_lt_one
  | prime_axis hp χ => exact hp.pos
  | prime_transverse hp χ => exact hp.pos
  | prime_square_axis hp hp2 χ hχ => exact pow_pos hp.pos _
  | prime_square_transverse hp hp2 χ hχ => exact pow_pos hp.pos _
  | four_zero => norm_num
  | four_unit => norm_num
  | four_middle => norm_num
  | tensor h χ hA hB ihA ihB => exact Nat.mul_pos ihA ihB

/-- Every literal atom carries a true auxiliary character and actual admissible even inducing
pair. This is proved through every constructor, independently of span generation. -/
lemma exists_character {q : ℕ} {χ : DirichletCharacter ℂ q} {K : ZMod q×ZMod q→ℂ}
    (hK : Atom q χ K) :
    ∃ ψ : DirichletCharacter ℂ q,HasCharacter ψ K∧InducingPairData.Admissible χ ψ := by
  induction hK with
  | one χ => exact ⟨1,one_character,one_admissible χ⟩
  | @prime_axis p hp χ =>
    have : NeZero p := ⟨hp.ne_zero⟩
    exact ⟨_,axis_character _,InducingPairData.of_alternatives χ _ (.inl rfl)⟩
  | @prime_transverse p hp χ =>
    have : NeZero p := ⟨hp.ne_zero⟩
    exact ⟨_,transverse_character _,InducingPairData.of_alternatives χ _ (.inr rfl)⟩
  | @prime_square_axis p hp hp2 χ hχ =>
    have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    exact ⟨_,axis_character _,InducingPairData.of_alternatives χ _ (.inl rfl)⟩
  | @prime_square_transverse p hp hp2 χ hχ =>
    have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    exact ⟨_,transverse_character _,InducingPairData.of_alternatives χ _ (.inr rfl)⟩
  | four_zero χ => exact ⟨1,four_zero_character,four_admissible χ⟩
  | four_unit χ => exact ⟨1,four_unit_character,four_admissible χ⟩
  | four_middle χ => exact ⟨1,four_middle_character,four_admissible χ⟩
  | @tensor m n h χ A B hA hB ihA ihB =>
    have : NeZero m := ⟨(level_pos hA).ne'⟩
    have : NeZero n := ⟨(level_pos hB).ne'⟩
    obtain ⟨ψ,hψ,aψ⟩ := ihA
    obtain ⟨φ,hφ,aφ⟩ := ihB
    exact ⟨BoundaryCharacterCRTProduct.character (ZMod.chineseRemainder h) ψ φ,
      BoundaryCharacterCRTProduct.tensor_character _ ψ φ A B hψ hφ,
      BoundaryCharacterCRTProduct.admissible h χ ψ φ aψ aφ⟩

end DirichletWeylBound.BoundaryAtomScalarCharacter
