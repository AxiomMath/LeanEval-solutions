module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Tactic.Group

public section

namespace CFSG.LeanEval.Ore.BSylow

/-- Sylow escape: if `F ↪ G` and `|F|_p = |G|_p`, and every element of `F` is a commutator,
then every `p`-element of `G` is a commutator. -/
theorem p_element_commutator {F G : Type*} [Group F] [Finite F] [Group G] [Finite G]
    (φ : F →* G) (hinj : Function.Injective φ) {p : ℕ} (hp : p.Prime)
    (hfac : (Nat.card F).factorization p = (Nat.card G).factorization p)
    (hF : commutatorSet F = Set.univ) :
    ∀ g : G, (∃ k : ℕ, orderOf g = p ^ k) → g ∈ commutatorSet G := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro g ⟨k, hk⟩
  obtain ⟨P⟩ : Nonempty (Sylow p F) := inferInstance
  let Pm : Subgroup G := (P : Subgroup F).map φ
  have hPm : IsPGroup p Pm := P.isPGroup'.map φ
  obtain ⟨Q, hQ⟩ := hPm.exists_le_sylow
  have hQe : Pm = Q := by
    refine Subgroup.eq_of_le_of_card_ge hQ ?_
    rw [Sylow.card_eq_multiplicity, ← hfac]
    show _ ≤ Nat.card ((P : Subgroup F).map φ)
    rw [Subgroup.card_map_of_injective hinj, Sylow.card_eq_multiplicity]
  have hg : IsPGroup p (Subgroup.zpowers g) := by
    refine IsPGroup.of_card (n := k) ?_
    rw [Nat.card_zpowers, hk]
  obtain ⟨Q', hQ'⟩ := hg.exists_le_sylow
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G Q Q'
  have hmem : g ∈ ((h • Q : Sylow p G) : Subgroup G) := by
    rw [hh]; exact hQ' (Subgroup.mem_zpowers g)
  rw [Sylow.coe_subgroup_smul] at hmem
  obtain ⟨q, hq, hqg⟩ := Subgroup.mem_smul_pointwise_iff_exists _ _ _ |>.mp hmem
  rw [← hQe] at hq
  obtain ⟨f, -, rfl⟩ := Subgroup.mem_map.mp hq
  obtain ⟨a, b, hab⟩ : f ∈ commutatorSet F := by rw [hF]; trivial
  refine ⟨h * φ a * h⁻¹, h * φ b * h⁻¹, ?_⟩
  rw [← hqg, ← hab]
  simp only [MulAut.smul_def, MulAut.conj_apply, map_commutatorElement, commutatorElement_def,
    map_mul, map_inv]

end CFSG.LeanEval.Ore.BSylow
