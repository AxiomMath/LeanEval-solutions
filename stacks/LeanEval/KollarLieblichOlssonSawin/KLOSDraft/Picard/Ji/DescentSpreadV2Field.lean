module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

set_option maxSynthPendingDepth 3

/-!
# Enlarging the field of definition by finitely many elements

If `k₀ → k` and `k₀` is essentially of finite type over `ℚ`, then `k₀(c₁, …, c_m) ⊆ k` is again,
and contains the `c_i`.
-/

@[expose] public noncomputable section

open Algebra

universe u

namespace KLOS.Ji

theorem essFiniteType_adjoin_range {k₀ k : Type u} [Field k₀] [Field k] [Algebra k₀ k] {m : ℕ}
    (c : Fin m → k) :
    Algebra.EssFiniteType k₀ (IntermediateField.adjoin k₀ (Set.range c)) := by
  classical
  let K := IntermediateField.adjoin k₀ (Set.range c)
  let gens : Finset K := Finset.univ.image fun i =>
    (⟨c i, IntermediateField.subset_adjoin k₀ _ ⟨i, rfl⟩⟩ : K)
  rw [Algebra.essFiniteType_iff]
  refine ⟨gens, fun x => ?_⟩
  have hmap : ∀ y ∈ Algebra.adjoin k₀ (Set.range c), ∃ z ∈ Algebra.adjoin k₀ (gens : Set K),
      (z : k) = y := by
    intro y hy
    have h1 : Algebra.adjoin k₀ (Set.range c) ≤
        (Algebra.adjoin k₀ (gens : Set K)).map K.val := by
      rw [AlgHom.map_adjoin]
      refine Algebra.adjoin_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨c i, IntermediateField.subset_adjoin k₀ _ ⟨i, rfl⟩⟩, by simp [gens], rfl⟩
    obtain ⟨z, hz, rfl⟩ := h1 hy
    exact ⟨z, hz, rfl⟩
  obtain ⟨r, hr, t, ht, hxrt⟩ := IntermediateField.mem_adjoin_iff_div.1 x.2
  obtain ⟨r', hr', hr'e⟩ := hmap r hr
  obtain ⟨t', ht', ht'e⟩ := hmap t ht
  by_cases ht0 : t = 0
  · have hx : x = 0 := Subtype.ext (by simpa [ht0] using hxrt)
    exact ⟨1, one_mem _, isUnit_one, by simp [hx]⟩
  · have ht'0 : t' ≠ 0 := fun h => ht0 (by rw [← ht'e, h]; rfl)
    refine ⟨t', ht', (isUnit_iff_ne_zero.2 ht'0), ?_⟩
    have : x * t' = r' := Subtype.ext (by
      simp only [IntermediateField.coe_mul, ht'e, hr'e, hxrt]
      field_simp)
    rw [this]; exact hr'

/-- Enlarging a field of definition `k₀ → k` by finitely many elements of `k`. -/
theorem exists_enlarge {k₀ k : Type u} [Field k₀] [Field k] [Algebra k₀ k]
    [CharZero k₀] [Algebra.EssFiniteType ℚ k₀] {m : ℕ} (c : Fin m → k) :
    ∃ (k₁ : Type u) (_ : Field k₁) (_ : Algebra k₀ k₁) (_ : Algebra k₁ k)
      (_ : IsScalarTower k₀ k₁ k) (_ : CharZero k₁), Algebra.EssFiniteType ℚ k₁ ∧
      ∀ i, ∃ c' : k₁, algebraMap k₁ k c' = c i := by
  classical
  haveI := essFiniteType_adjoin_range (k₀ := k₀) c
  haveI : CharZero k := (RingHom.charZero_iff (algebraMap k₀ k).injective).1 ‹_›
  haveI : CharZero (IntermediateField.adjoin k₀ (Set.range c)) :=
    (algebraMap (IntermediateField.adjoin k₀ (Set.range c)) k).charZero
  refine ⟨IntermediateField.adjoin k₀ (Set.range c), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, fun i => ⟨⟨c i, IntermediateField.subset_adjoin k₀ _ ⟨i, rfl⟩⟩, rfl⟩⟩
  exact Algebra.EssFiniteType.comp ℚ k₀ (IntermediateField.adjoin k₀ (Set.range c))

/-- Enlarging a field of definition by finitely many elements indexed by a finite type. -/
theorem exists_enlarge' {k₀ k : Type u} [Field k₀] [Field k] [Algebra k₀ k]
    [CharZero k₀] [Algebra.EssFiniteType ℚ k₀] {ι : Type} [Finite ι] (c : ι → k) :
    ∃ (k₁ : Type u) (_ : Field k₁) (_ : Algebra k₀ k₁) (_ : Algebra k₁ k)
      (_ : IsScalarTower k₀ k₁ k) (_ : CharZero k₁), Algebra.EssFiniteType ℚ k₁ ∧
      ∀ i, ∃ c' : k₁, algebraMap k₁ k c' = c i := by
  obtain ⟨m, ⟨eq⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨k₁, i1, i2, i3, i4, i5, i6, hc⟩ := exists_enlarge (k₀ := k₀) (fun j : Fin m => c (eq.symm j))
  exact ⟨k₁, i1, i2, i3, i4, i5, i6, fun i => by simpa using hc (eq i)⟩

end KLOS.Ji

end
