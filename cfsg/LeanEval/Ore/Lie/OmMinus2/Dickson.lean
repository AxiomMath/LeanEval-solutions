module

public import LeanEval.Ore.Lie.OmMinus2.Basic
public import CFSG.RankThree.Literature.FSmithOrthogonal

/-!
# The Dickson invariant: `[O, O]` has index at least `2` in `O`
-/

public section

namespace CFSG.LeanEval.Ore.OmM2

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

open Matrix TauCeti QuadraticMap
open scoped commutatorElement

theorem irreducible_one_one : ∀ s : ZMod 2, s ^ 2 + 1 * s + 1 ≠ 0 := by decide

theorem nd (m : ℕ) : (_root_.QuadraticMap.polarBilin (qs2 m)).Nondegenerate :=
  CFSG.LieType.Universal.Spin.nondegenerate_polarBilin_quadMinus_of_finite (m + 1) (ZMod 2)
    irreducible_one_one

theorem commutator_le_omega (m : ℕ) : ⁅Orth m, Orth m⁆ ≤ CFSG.RankThree.OrthogonalInvolutions.omegaGroup (qs2 m) (nd m) := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  have h1 : CFSG.RankThree.OrthogonalInvolutions.dicksonHom (qs2 m) (nd m) ⁅(⟨a, ha⟩ : Orth m), ⟨b, hb⟩⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  have h2 : (⁅(⟨a, ha⟩ : Orth m), ⟨b, hb⟩⁆) ∈ (CFSG.RankThree.OrthogonalInvolutions.dicksonHom (qs2 m) (nd m)).ker := h1
  rw [CFSG.RankThree.OrthogonalInvolutions.dicksonHom_ker, Subgroup.mem_subgroupOf] at h2
  exact h2

instance finiteOrth (m : ℕ) : Finite (V m ≃ₗ[ZMod 2] V m) :=
  Finite.of_injective (fun f : V m ≃ₗ[ZMod 2] V m => (f : V m → V m)) DFunLike.coe_injective

theorem two_mul_card_commutator_le (m : ℕ) :
    2 * Nat.card (⁅Orth m, Orth m⁆ : Subgroup (V m ≃ₗ[ZMod 2] V m)) ≤ Nat.card (Orth m) := by
  have hrel := CFSG.RankThree.OrthogonalInvolutions.relIndex_omegaGroup (qs2 m) (nd m)
  have hle : CFSG.RankThree.OrthogonalInvolutions.omegaGroup (qs2 m) (nd m) ≤ Orth m := CFSG.RankThree.OrthogonalInvolutions.omegaGroup_le _ _
  have h1 : Nat.card ((CFSG.RankThree.OrthogonalInvolutions.omegaGroup (qs2 m) (nd m)).subgroupOf (Orth m)) * 2 = Nat.card (Orth m) := by
    have := Subgroup.card_mul_index ((CFSG.RankThree.OrthogonalInvolutions.omegaGroup (qs2 m) (nd m)).subgroupOf (Orth m))
    rw [Subgroup.relIndex] at hrel
    rw [hrel] at this
    exact this
  have h2 : Nat.card ((CFSG.RankThree.OrthogonalInvolutions.omegaGroup (qs2 m) (nd m)).subgroupOf (Orth m)) =
      Nat.card (CFSG.RankThree.OrthogonalInvolutions.omegaGroup (qs2 m) (nd m)) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have h3 : Nat.card (⁅Orth m, Orth m⁆ : Subgroup (V m ≃ₗ[ZMod 2] V m)) ≤ Nat.card (CFSG.RankThree.OrthogonalInvolutions.omegaGroup (qs2 m) (nd m)) :=
    Subgroup.card_le_of_le (commutator_le_omega m)
  omega

theorem commutator_eq_omega (m : ℕ) (hm : 2 ≤ m) :
    (⁅Orth m, Orth m⁆ : Subgroup (V m ≃ₗ[ZMod 2] V m)) =
      CFSG.RankThree.OrthogonalInvolutions.omegaGroup (qs2 m) (nd m) := by
  have h6 : 6 ≤ Module.finrank (ZMod 2) (V m) := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp [Idx]; omega
  exact CFSG.RankThree.Literature.FSmith.commutator_orthogonalGroup_eq_omegaGroup (nd m) h6

/-- For `m ≥ 2`: an orthogonal map is a product of commutators iff its Dickson invariant is trivial. -/
theorem dickson_eq_one_iff (m : ℕ) (hm : 2 ≤ m) (g : Orth m) :
    CFSG.RankThree.OrthogonalInvolutions.dicksonHom (qs2 m) (nd m) g = 1 ↔
      g.1 ∈ (⁅Orth m, Orth m⁆ : Subgroup (V m ≃ₗ[ZMod 2] V m)) := by
  rw [commutator_eq_omega m hm, ← MonoidHom.mem_ker,
    CFSG.RankThree.OrthogonalInvolutions.dicksonHom_ker, Subgroup.mem_subgroupOf]

end CFSG.LeanEval.Ore.OmM2
