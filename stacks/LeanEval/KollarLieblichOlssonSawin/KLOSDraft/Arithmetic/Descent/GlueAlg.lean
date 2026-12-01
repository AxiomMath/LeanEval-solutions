module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Algebra.Group.Subgroup.Finite

set_option maxSynthPendingDepth 3

/-!
# Glue, the group-theoretic core (node G4 of `blueprint/B-LNT-glue.md`)

Let `M` be an additive commutative group (the sections `𝒥(U_k̄)`), `N ≤ M` a subgroup (the trace
`τB(k̄)`), and `ψ : M →+ Q` a homomorphism to a finitely generated commutative group (the
Shioda–Tate map `M → Num(T̃)/⟨vertical⟩`).  If `n • (ker ψ) ⊆ N`, `N` is `n`-divisible and `M[n]` is
finite, then `M = N + ⟨G⟩` for a finite set `G`.
-/

@[expose] public noncomputable section

namespace KLOS.Descent.Glue

variable {M : Type*} [AddCommGroup M]

/-- **G4.**  The finite-generation statement `hfg` from the Shioda–Tate data (additive form). -/
theorem exists_finset_of_ker_le_trace (N : AddSubgroup M) {Q : Type*} [AddCommGroup Q]
    [AddGroup.FG Q] (ψ : M →+ Q) (n : ℕ) (hn : 0 < n)
    (hdiv : ∀ b ∈ N, ∃ b' ∈ N, n • b' = b)
    (hker : ∀ y, ψ y = 0 → n • y ∈ N)
    (htors : {y : M | n • y = 0}.Finite) :
    ∃ G : Finset M, ∀ s : M, ∃ a ∈ N, ∃ g ∈ AddSubgroup.closure (G : Set M), s = a + g := by
  classical
  -- the image of `ψ` is finitely generated
  have hfg : (ψ.range).FG := by
    haveI : Module.Finite ℤ Q := inferInstance
    haveI : IsNoetherian ℤ Q := inferInstance
    have := IsNoetherian.noetherian (AddSubgroup.toIntSubmodule ψ.range)
    rwa [Submodule.fg_iff_addSubgroup_fg] at this
  obtain ⟨S, hS, hSfin⟩ := (AddSubgroup.fg_iff _).1 hfg
  have hSr : ∀ q ∈ S, ∃ m : M, ψ m = q := fun q hq => by
    have : q ∈ ψ.range := hS ▸ AddSubgroup.subset_closure hq
    exact this
  choose! lift hlift using hSr
  let T := htors.toFinset
  refine ⟨hSfin.toFinset.image lift ∪ T, fun s => ?_⟩
  have hs : ψ s ∈ AddSubgroup.closure S := by rw [hS]; exact ⟨s, rfl⟩
  have hmap : ψ.range ≤ (AddSubgroup.closure (lift '' S)).map ψ := by
    rw [← hS, AddSubgroup.closure_le]
    intro q hq
    exact ⟨lift q, AddSubgroup.subset_closure ⟨q, hq, rfl⟩, hlift q hq⟩
  obtain ⟨g, hg, hgs⟩ := hmap ⟨s, rfl⟩
  have hgG : g ∈ AddSubgroup.closure (↑(hSfin.toFinset.image lift ∪ T) : Set M) := by
    refine AddSubgroup.closure_mono ?_ hg
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hx
    simp only [Finset.coe_union, Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_union,
      Set.mem_image]
    exact Or.inl ⟨q, hq, rfl⟩
  obtain ⟨b', hb', hb'e⟩ := hdiv _ (hker (s - g) (by simp [hgs]))
  have hT : s - g - b' ∈ AddSubgroup.closure (↑(hSfin.toFinset.image lift ∪ T) : Set M) := by
    apply AddSubgroup.subset_closure
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, T, Set.Finite.coe_toFinset,
      Set.mem_setOf_eq]
    refine Or.inr ?_
    rw [smul_sub, hb'e]; simp
  refine ⟨b', hb', (s - g - b') + g, AddSubgroup.add_mem _ hT hgG, by abel⟩

end KLOS.Descent.Glue

end
