module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# Topological lemmas for the base-locus leaf

On a noetherian sober space, a proper closed subset of `closure {a}` is a finite set of closed
points as soon as every point of `closure {a}` other than `a` is closed.
-/

@[expose] public noncomputable section

open TopologicalSpace Topology

namespace KLOS.Lsim.Dense

section Top

variable {T : Type*} [TopologicalSpace T] [QuasiSober T] [T0Space T] [NoetherianSpace T]

theorem proper_closed_finite (a : T) (hH : ∀ y, a ⤳ y → y ≠ a → IsClosed ({y} : Set T))
    {W : Set T} (hW : IsClosed W) (hWa : W ⊆ closure {a}) (hne : ¬ closure {a} ⊆ W) :
    W.Finite ∧ ∀ y ∈ W, IsClosed ({y} : Set T) := by
  obtain ⟨S, hS, hWS⟩ := NoetherianSpace.exists_finset_irreducible (⟨W, hW⟩ : Closeds T)
  have key : ∀ k ∈ S, ∃ y, (k : Set T) = {y} ∧ IsClosed ({y} : Set T) ∧ y ∈ W := by
    intro k hk
    have hirr : IsIrreducible (k : Set T) := hS ⟨k, hk⟩
    have hkW : (k : Set T) ⊆ W := by
      have : k ≤ ⟨W, hW⟩ := by rw [hWS]; exact Finset.le_sup (f := id) hk
      exact this
    obtain ⟨y, hy⟩ := QuasiSober.sober hirr k.isClosed
    have hyk : y ∈ (k : Set T) := hy.mem
    have hya : a ⤳ y := specializes_iff_mem_closure.2 (by
      have := hkW.trans hWa hyk
      exact this)
    have hya' : y ≠ a := by
      rintro rfl
      apply hne
      have : closure {y} = (k : Set T) := hy.def
      rw [this]; exact hkW
    have hcl : IsClosed ({y} : Set T) := hH y hya hya'
    refine ⟨y, ?_, hcl, hkW hyk⟩
    have : closure {y} = (k : Set T) := hy.def
    rw [← this, hcl.closure_eq]
  have hfin : W = ⋃ k ∈ S, (k : Set T) := by
    have h2 := congrArg (fun c : Closeds T => (c : Set T)) hWS
    simpa [Closeds.coe_finset_sup] using h2
  have hset : W = ⋃ k ∈ S, (k : Set T) := hfin
  refine ⟨?_, ?_⟩
  · rw [hset]
    refine Set.Finite.biUnion S.finite_toSet fun k hk => ?_
    obtain ⟨y, hy, -⟩ := key k hk
    rw [hy]; exact Set.finite_singleton y
  · intro z hz
    rw [hset] at hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨k, hk, hzk⟩ := hz
    obtain ⟨y, hy, hcl, -⟩ := key k hk
    rw [hy] at hzk
    rw [Set.mem_singleton_iff.1 hzk]; exact hcl

end Top

end KLOS.Lsim.Dense

end
