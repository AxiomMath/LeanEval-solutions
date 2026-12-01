module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

public section

namespace CFSG.LeanEval.Ore.F2

open Module

universe u v

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

theorem exists_ext_one [FiniteDimensional K V] (P : Submodule K V) {q : ℕ}
    (hq : q < finrank K P) (s : Fin q → V) (hs : ∀ i, s i ∈ P) (hli : LinearIndependent K s) :
    ∃ y ∈ P, y ∉ Submodule.span K (Set.range s) := by
  by_contra h
  push Not at h
  have hle : P ≤ Submodule.span K (Set.range s) := h
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli] at h1
  simp at h1
  omega

theorem exists_ext [FiniteDimensional K V] (P : Submodule K V) (m : ℕ) (hm : m ≤ finrank K P) :
    ∀ r q : ℕ, ∀ hqr : q + r = m, ∀ s : Fin q → V, (∀ i, s i ∈ P) → LinearIndependent K s →
      ∃ w : Fin m → V, (∀ j, w j ∈ P) ∧ LinearIndependent K w ∧
        ∀ i : Fin q, w (Fin.castLE (by omega) i) = s i := by
  intro r
  induction r with
  | zero =>
    intro q hq s hs hli
    subst hq
    exact ⟨s, hs, hli, fun i => rfl⟩
  | succ r ih =>
    intro q hq s hs hli
    obtain ⟨y, hyP, hy⟩ := exists_ext_one P (q := q) (by omega) s hs hli
    have hli' : LinearIndependent K (Fin.snoc s y : Fin (q + 1) → V) := by
      rw [linearIndependent_fin_snoc]
      exact ⟨hli, hy⟩
    have hs' : ∀ i, (Fin.snoc s y : Fin (q + 1) → V) i ∈ P := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hyP
      · simpa using hs j
    obtain ⟨w, hwP, hwli, hw⟩ := ih (q + 1) (by omega) _ hs' hli'
    refine ⟨w, hwP, hwli, fun i => ?_⟩
    have := hw (Fin.castSucc i)
    rw [Fin.snoc_castSucc] at this
    rw [← this]
    congr 1

end CFSG.LeanEval.Ore.F2
