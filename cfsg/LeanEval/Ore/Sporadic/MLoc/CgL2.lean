module

public import LeanEval.Ore.Sporadic.MLoc.CgenSplit
public import Mathlib.GroupTheory.Sylow
public import CFSG.YGroups.Y443.Tri.Finiteness

/-!
# `CgL2`: a candidate of `H_Cgen′` has no `2`-power order

`Hmat` contains a Sylow 2-subgroup of `M` (both have 2-part `2^46`), so every 2-element of `M`
has an `Hmat`-conjugate.
-/

@[expose] public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open Pointwise

/-- A subgroup with the full `p`-part contains a conjugate of every `p`-power-order element. -/
theorem exists_conj_mem_of_full_part {G : Type*} [Group G] [Finite G] (H : Subgroup G) (p : ℕ)
    [Fact p.Prime] (hH : (Nat.card H).factorization p = (Nat.card G).factorization p) {g : G}
    {k : ℕ} (hg : orderOf g = p ^ k) : ∃ c : G, c⁻¹ * g * c ∈ H := by
  obtain ⟨S0⟩ : Nonempty (Sylow p H) := inferInstance
  set T : Subgroup G := (S0 : Subgroup H).map H.subtype with hT
  have hTc : Nat.card T = p ^ (Nat.card G).factorization p := by
    rw [hT, Subgroup.card_map_of_injective H.subtype_injective, Sylow.card_eq_multiplicity, hH]
  have hTp : IsPGroup p T := by
    apply IsPGroup.of_card (n := (Nat.card G).factorization p); exact hTc
  obtain ⟨S', hS'⟩ := hTp.exists_le_sylow
  have hS'c : Nat.card S' = p ^ (Nat.card G).factorization p := Sylow.card_eq_multiplicity S'
  have hTS : T = S' := Subgroup.eq_of_le_of_card_ge hS' (by rw [hS'c, hTc])
  have hgp : IsPGroup p (Subgroup.zpowers g) :=
    IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hg])
  obtain ⟨S, hS⟩ := hgp.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G S' S
  refine ⟨c, ?_⟩
  have hgS : g ∈ (S : Subgroup G) := hS (Subgroup.mem_zpowers g)
  rw [← hc, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hgS
  have h1 : c⁻¹ * g * c ∈ T := by
    rw [hTS]
    simpa [MulAut.smul_def, MulAut.conj_apply] using hgS
  obtain ⟨h, -, hh⟩ := h1
  rw [← hh]; exact h.2

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open

theorem factorization_two_of {n a m : ℕ} (h : n = 2 ^ a * m) (hm : ¬ 2 ∣ m) :
    n.factorization 2 = a := by
  have hm0 : m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero 2)
  rw [h, Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

theorem cgL2 : CgL2 := by
  intro g hC k hk
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : (Nat.card Gmat).factorization 2 = 46 := by
    rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
    exact factorization_two_of (m := monsterOrder / 2 ^ 46)
      (by norm_num [monsterOrder]) (by norm_num [monsterOrder])
  have hH : (Nat.card HmatG).factorization 2 = 46 := by
    have : Nat.card HmatG = twoBCentralizerOrder := by
      rw [HmatG, Nat.card_congr (Subgroup.subgroupOfEquivOfLe Hmat_le_Gmat).toEquiv]
      exact natCard_Gvis
    rw [this]
    exact factorization_two_of (m := twoBCentralizerOrder / 2 ^ 46)
      (by norm_num [twoBCentralizerOrder]) (by norm_num [twoBCentralizerOrder])
  obtain ⟨c, hc⟩ := exists_conj_mem_of_full_part HmatG 2 (hH.trans hG.symm) hk
  exact hC.2.1 c⁻¹ (by simpa using hc)

end CFSG.LeanEval.Ore.M
