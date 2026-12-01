module

public import LeanEval.Ore.Lie.PSp.Borel

/-!
# Triangularity of linear maps w.r.t. a basis and a position function

`LoUniMap b p F` : `F (b c) ∈ b c + span {b a | p c < p a}` (lower unitriangular), `UpUniMap` the
upper version.  For `ι = Fin n ⊕ Fin n`, `p = pos n` these are exactly `IsLoUni` / `IsUpUni` of
`LinearMap.toMatrix b b F`.
-/

public section

namespace CFSG.LeanEval.Ore.PSpGauss

open Module PSpTorus

variable {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}

/-- `F (b c) - b c` lies in the span of the strictly later basis vectors. -/
@[expose] def LoUniMap (b : Basis ι K V) (p : ι → ℕ) (F : V →ₗ[K] V) : Prop :=
  ∀ c, F (b c) - b c ∈ Submodule.span K (b '' {a | p c < p a})

/-- `F (b c) - b c` lies in the span of the strictly earlier basis vectors. -/
@[expose] def UpUniMap (b : Basis ι K V) (p : ι → ℕ) (F : V →ₗ[K] V) : Prop :=
  ∀ c, F (b c) - b c ∈ Submodule.span K (b '' {a | p a < p c})

lemma mem_span_image_iff (b : Basis ι K V) (x : V) (s : Set ι) :
    x ∈ Submodule.span K (b '' s) ↔ ∀ a, a ∉ s → b.repr x a = 0 := by
  rw [Basis.mem_span_image]
  constructor
  · intro h a ha
    by_contra h0
    exact ha (h (Finsupp.mem_support_iff.mpr h0))
  · intro h a ha
    by_contra has
    exact Finsupp.mem_support_iff.mp ha (h a has)

variable {n : ℕ}

lemma repr_sub_self [Fintype ι] [DecidableEq ι] (b : Basis ι K V) (F : V →ₗ[K] V) (c a : ι) :
    b.repr (F (b c) - b c) a = (LinearMap.toMatrix b b F) a c - if a = c then 1 else 0 := by
  rw [map_sub, Finsupp.sub_apply, LinearMap.toMatrix_apply, Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

theorem isLoUni_toMatrix_iff (b : Basis (Fin n ⊕ Fin n) K V) (F : V →ₗ[K] V) :
    IsLoUni (LinearMap.toMatrix b b F) ↔ LoUniMap b (pos n) F := by
  constructor
  · rintro ⟨h0, h1⟩ c
    rw [mem_span_image_iff]
    intro a ha
    rw [repr_sub_self]
    by_cases hac : a = c
    · subst hac; simp [h1]
    · have : pos n a < pos n c := by
        have hne : pos n a ≠ pos n c := fun h => hac (pos_injective h)
        simp only [Set.mem_setOf_eq, not_lt] at ha
        omega
      simp [hac, h0 a c this]
  · intro h
    refine ⟨fun a c hac => ?_, fun a => ?_⟩
    · have := (mem_span_image_iff b _ _).1 (h c) a (by simp only [Set.mem_setOf_eq, not_lt]; omega)
      rw [repr_sub_self] at this
      have hne : a ≠ c := fun e => by subst e; omega
      simpa [hne] using this
    · have := (mem_span_image_iff b _ _).1 (h a) a (by simp)
      rw [repr_sub_self] at this
      simpa [sub_eq_zero] using this

theorem isUpUni_toMatrix_iff (b : Basis (Fin n ⊕ Fin n) K V) (F : V →ₗ[K] V) :
    IsUpUni (LinearMap.toMatrix b b F) ↔ UpUniMap b (pos n) F := by
  constructor
  · rintro ⟨h0, h1⟩ c
    rw [mem_span_image_iff]
    intro a ha
    rw [repr_sub_self]
    by_cases hac : a = c
    · subst hac; simp [h1]
    · have : pos n c < pos n a := by
        have hne : pos n a ≠ pos n c := fun h => hac (pos_injective h)
        simp only [Set.mem_setOf_eq, not_lt] at ha
        omega
      simp [hac, h0 a c this]
  · intro h
    refine ⟨fun a c hac => ?_, fun a => ?_⟩
    · have := (mem_span_image_iff b _ _).1 (h c) a (by simp only [Set.mem_setOf_eq, not_lt]; omega)
      rw [repr_sub_self] at this
      have hne : a ≠ c := fun e => by subst e; omega
      simpa [hne] using this
    · have := (mem_span_image_iff b _ _).1 (h a) a (by simp)
      rw [repr_sub_self] at this
      simpa [sub_eq_zero] using this

end CFSG.LeanEval.Ore.PSpGauss
