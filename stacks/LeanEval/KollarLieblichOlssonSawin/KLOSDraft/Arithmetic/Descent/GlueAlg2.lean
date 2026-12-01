module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Algebra.Group.Subgroup.Finite

set_option maxSynthPendingDepth 3

/-!
# Glue, the abstract group-theoretic core with a descent hypothesis (node G4′)

`M = 𝒥̄(Ū)`, `P = 𝒥̄(U_Ω)` (points over `Ω`), `j : M → P` the inclusion of sections,
`t : T = B(Ω) → P` the trace, `ψ : M → Q` the Shioda–Tate map into a finitely generated group.
Hypotheses: `T` is `n`-divisible, `n`-torsion points of `P` come from sections (N6
`torsion_sections_descend`), `ψ y = 1 ⇒ j(y)^n ∈ t(T)`, and finitely many sections have `j g ^ n = 1`.
Then `P = t(T) · j(⟨G⟩)` on `j(M)`: this is exactly the shape of `hfg`.
-/

@[expose] public noncomputable section

namespace KLOS.Descent.Glue

/-- **G4′.** -/
theorem exists_finset_of_descent {M P T Q : Type*} [CommGroup M] [CommGroup P] [CommGroup T]
    [CommGroup Q] [Group.FG Q] (j : M →* P) (t : T →* P) (ψ : M →* Q) (n : ℕ) (hn : 0 < n)
    (hdiv : ∀ a : T, ∃ a' : T, a' ^ n = a)
    (hdesc : ∀ q : P, q ^ n = 1 → ∃ g : M, j g = q)
    (hker : ∀ y : M, ψ y = 1 → ∃ a : T, j y ^ n = t a)
    (htors : {g : M | j g ^ n = 1}.Finite) :
    ∃ G : Finset M, ∀ s : M, ∃ a : T, ∃ g ∈ Subgroup.closure (G : Set M), j s = t a * j g := by
  classical
  have hfg : (ψ.range).FG := by
    haveI : AddGroup.FG (Additive Q) := inferInstance
    haveI : Module.Finite ℤ (Additive Q) := inferInstance
    haveI : IsNoetherian ℤ (Additive Q) := inferInstance
    have := IsNoetherian.noetherian (AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup ψ.range))
    rw [Submodule.fg_iff_addSubgroup_fg] at this
    exact (Subgroup.fg_iff_add_fg _).2 this
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff _).1 hfg
  have hSr : ∀ q ∈ S, ∃ m : M, ψ m = q := fun q hq => by
    have : q ∈ ψ.range := hS ▸ Subgroup.subset_closure hq
    exact this
  choose! lift hlift using hSr
  let T' := htors.toFinset
  refine ⟨hSfin.toFinset.image lift ∪ T', fun s => ?_⟩
  have hmap : ψ.range ≤ (Subgroup.closure (lift '' S)).map ψ := by
    rw [← hS, Subgroup.closure_le]
    intro q hq
    exact ⟨lift q, Subgroup.subset_closure ⟨q, hq, rfl⟩, hlift q hq⟩
  obtain ⟨g, hg, hgs⟩ := hmap ⟨s, rfl⟩
  have hgG : g ∈ Subgroup.closure (↑(hSfin.toFinset.image lift ∪ T') : Set M) := by
    refine Subgroup.closure_mono ?_ hg
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hx
    simp only [Finset.coe_union, Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_union,
      Set.mem_image]
    exact Or.inl ⟨q, hq, rfl⟩
  obtain ⟨a, ha⟩ := hker (s * g⁻¹) (by simp [hgs])
  obtain ⟨a', ha'⟩ := hdiv a
  have hq : (j (s * g⁻¹) * (t a')⁻¹) ^ n = 1 := by
    rw [mul_pow, inv_pow, ← map_pow, ← map_pow, ha', ← ha]
    simp [map_pow]
  obtain ⟨g1, hg1⟩ := hdesc _ hq
  have hg1T : g1 ∈ Subgroup.closure (↑(hSfin.toFinset.image lift ∪ T') : Set M) := by
    apply Subgroup.subset_closure
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, T', Set.Finite.coe_toFinset,
      Set.mem_setOf_eq]
    refine Or.inr ?_
    rw [hg1]; exact hq
  refine ⟨a', g1 * g, Subgroup.mul_mem _ hg1T hgG, ?_⟩
  rw [map_mul, hg1, map_mul, map_inv]
  simp [mul_comm, mul_left_comm]

end KLOS.Descent.Glue

end
