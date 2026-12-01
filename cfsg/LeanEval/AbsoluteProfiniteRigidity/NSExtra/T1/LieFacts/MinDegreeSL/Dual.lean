module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Additive characters of `F^ι`

Fix a nontrivial additive character `ψ₀` of a finite field `F`.  Every additive character of
`ι → F` (complex valued) is `c ↦ ψ₀ (u ⬝ c)` for a unique `u : ι → F`.

## Main results

* `dotChar ψ₀ u`: the character `c ↦ ψ₀ (u ⬝ c)`.
* `exists_addChar_ne_one`: a finite field has a nontrivial complex additive character.
* `dotChar_injective`, `dotChar_surjective`: `u ↦ dotChar ψ₀ u` is a bijection onto the characters.
* `dotChar_ne_one`: `dotChar ψ₀ u` is nontrivial for `u ≠ 0`.

## Blueprint

Helper for the minimal-degree argument of `LieFacts/MinDegreeSL.lean`, i.e. node `LS-A`
(`lieQuasirandomWeak_typeA`) of `BLUEPRINT.md`.

## References

Landazuri–Seitz, J. Algebra 32 (1974); Nikolov–Segal, arXiv 1102.3037 (Invent. Math. 190 (2012)),
Prop. 1.22.  The lemmas themselves are standard Pontryagin duality for `F^ι`.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open Matrix

variable {F : Type*} [Field F] [Fintype F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The character `c ↦ ψ₀ (u ⬝ c)` of `ι → F`. -/
noncomputable def dotChar (ψ₀ : AddChar F ℂ) (u : ι → F) : AddChar (ι → F) ℂ where
  toFun c := ψ₀ (u ⬝ᵥ c)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [dotProduct_add, AddChar.map_add_eq_mul]

/-- Evaluation of `dotChar ψ₀ u` at `c`. -/
@[simp] lemma dotChar_apply (ψ₀ : AddChar F ℂ) (u c : ι → F) :
    dotChar ψ₀ u c = ψ₀ (u ⬝ᵥ c) := rfl

/-- A finite field has a nontrivial complex additive character. -/
lemma exists_addChar_ne_one : ∃ ψ₀ : AddChar F ℂ, ψ₀ ≠ 1 := by
  classical
  have h : 1 < Fintype.card (AddChar F ℂ) := by
    rw [AddChar.card_eq]; exact Fintype.one_lt_card
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 h
  by_cases ha : a = 1
  · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
  · exact ⟨a, ha⟩

/-- An additive character never takes the value `0`. -/
lemma addChar_ne_zero (ψ : AddChar F ℂ) (x : F) : ψ x ≠ 0 := fun h => by
  have := ψ.map_add_eq_mul x (-x)
  simp [h] at this

/-- For a nontrivial `ψ₀`, the map `u ↦ dotChar ψ₀ u` is injective. -/
lemma dotChar_injective {ψ₀ : AddChar F ℂ} (hψ : ψ₀ ≠ 1) :
    Function.Injective (dotChar (ι := ι) ψ₀) := by
  intro u u' h
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  apply hψ
  refine DFunLike.ext _ _ fun a => ?_
  have hsub : u i - u' i ≠ 0 := sub_ne_zero.2 hi
  have h1 := DFunLike.congr_fun h (Pi.single i (a / (u i - u' i)))
  simp only [dotChar_apply, dotProduct_single] at h1
  have : a = u i * (a / (u i - u' i)) - u' i * (a / (u i - u' i)) := by
    rw [← sub_mul]; field_simp
  rw [this, AddChar.map_sub_eq_div, h1, div_self (addChar_ne_zero _ _)]
  simp

/-- For a nontrivial `ψ₀`, every additive character of `ι → F` is some `dotChar ψ₀ u` (by
injectivity and cardinality of the dual group). -/
lemma dotChar_surjective {ψ₀ : AddChar F ℂ} (hψ : ψ₀ ≠ 1) :
    Function.Surjective (dotChar (ι := ι) ψ₀) := by
  classical
  have := (Fintype.bijective_iff_injective_and_card (dotChar (ι := ι) ψ₀)).2
    ⟨dotChar_injective hψ, by rw [AddChar.card_eq]⟩
  exact this.2

/-- For a nontrivial `ψ₀` and `u ≠ 0`, the character `dotChar ψ₀ u` is nontrivial. -/
lemma dotChar_ne_one {ψ₀ : AddChar F ℂ} (hψ : ψ₀ ≠ 1) {u : ι → F} (hu : u ≠ 0) :
    dotChar ψ₀ u ≠ 1 := by
  intro h
  apply hu
  refine dotChar_injective hψ (h.trans ?_)
  ext c
  simp

end NikolovSegal.KeyThm.T1
