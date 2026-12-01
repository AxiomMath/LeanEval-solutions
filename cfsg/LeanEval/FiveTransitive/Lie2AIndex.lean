module

public import LeanEval.FiveTransitive.Hyp
public import CFSG.Adapters.LieModelSimple
public import CFSG.Adapters.StatedClassicalUnitaryOrders

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Open

/-- Helper for `psu_index_lower`: if `K ≤ G` is not inside the normal core of `H`, then `K` moves
some coset `x ∈ G/H` and the `K`-orbit of `x` has size `[K : K_x] ≤ [G : H]`. -/
theorem exists_stabilizer_index_le {G : Type} [Group G] [Finite G] (H K : Subgroup G)
    (hK : ¬ K ≤ H.normalCore) :
    ∃ x : G ⧸ H, MulAction.stabilizer K x ≠ ⊤ ∧ (MulAction.stabilizer K x).index ≤ H.index := by
  have h1 : ∃ x : G ⧸ H, MulAction.stabilizer K x ≠ ⊤ := by
    by_contra hcon
    push Not at hcon
    apply hK
    rw [Subgroup.normalCore_eq_ker]
    intro k hk
    rw [MonoidHom.mem_ker]
    ext x
    have h2 : (⟨k, hk⟩ : K) ∈ MulAction.stabilizer K x := by rw [hcon x]; trivial
    exact h2
  obtain ⟨x, hx⟩ := h1
  refine ⟨x, hx, ?_⟩
  rw [MulAction.index_stabilizer]
  calc (MulAction.orbit K x).ncard ≤ (Set.univ : Set (G ⧸ H)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = H.index := by rw [Set.ncard_univ]; rfl

/-- The model is a finite group. -/
theorem psu_model_finite {r p f : ℕ} {G : Type} [Group G]
    (hmodel : StatedClassicalModel G .PSU (r + 1) p f) : Finite G := by
  obtain ⟨-, K, _, hKfin, -, ⟨φ⟩⟩ := hmodel
  exact Finite.of_equiv _ φ.symm.toEquiv

/-- The model is simple. -/
theorem psu_model_simple {r p f : ℕ} {G : Type} [Group G]
    (hmodel : StatedClassicalModel G .PSU (r + 1) p f) : IsSimpleGroup G :=
  CFSG.Open.StatedAPI.isSimpleGroup_of_statedClassicalModel hmodel

/-- Transfer of index bounds from a nontrivial subgroup `K` of a finite simple group `G`: if every
proper subgroup of `K` has index at least `N` in `K`, so does every proper subgroup `H` of `G`
in `G` (`N ≤ H.index`). -/
theorem index_ge_of_subgroup {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (H K : Subgroup G) (hH : H ≠ ⊤) (hK : K ≠ ⊥) (N : ℕ)
    (hN : ∀ L : Subgroup K, L ≠ ⊤ → N ≤ L.index) : N ≤ H.index := by
  have hcore : H.normalCore = ⊥ := by
    rcases (inferInstance : IsSimpleGroup G).eq_bot_or_eq_top_of_normal H.normalCore
      with h | h
    · exact h
    · exact absurd (top_le_iff.mp (h ▸ H.normalCore_le)) hH
  obtain ⟨x, hx, hle⟩ := exists_stabilizer_index_le H K (by
    rw [hcore]; intro h; exact hK (le_bot_iff.mp h))
  exact (hN _ hx).trans hle

end CFSG.Applications.LeanEval.FiveTransitive
