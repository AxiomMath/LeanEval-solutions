module

public import LeanEval.Ore.Sporadic.M3B.FixIn4

/-!
# M3B P14: `FixUniqueIn H0 C wH0`

Extra leaf: `hCw : 6635520 ≤ |C_R(ρ wH0)|` (`R = ρ(H0)`; P9/P10: the preimage in `2Suz` of `C_Suz(2A)`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B

open Module Matrix CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned CFSG.Monster.Existence CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterElevenLocal

/-- `|C_C(zH0)| ≥ 6|Suz|` -/
theorem card_cent_zC_ge (hB : Bridge) (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hcard : Nat.card rhoH0.range = 2 * 448345497600) :
    6 * 448345497600 ≤
      Nat.card ↥(Subgroup.centralizer ({zH0} : Set Gmat) ⊓ Subgroup.centralizer ({tbw} : Set Gmat)) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hlow := card_cent_zH0_ge hB hker hcard
  have hle : Subgroup.centralizer ({zH0} : Set Gmat) ⊓ (H0 : Subgroup Gmat) ≤
      Subgroup.centralizer ({zH0} : Set Gmat) ⊓ Subgroup.centralizer ({tbw} : Set Gmat) :=
    inf_le_inf_left _ H0_sub_C
  exact hlow.trans (Subgroup.card_le_of_le hle)

theorem hFw_of (hB : Bridge) (I : Cls hB)
    (hCw : 6635520 ≤ Nat.card ↥(Subgroup.centralizer ({rhoH0 ⟨wH0, wH0_mem hB⟩} :
      Set (GL (Fin 12) (ZMod 3))) ⊓ rhoH0.range)) :
    FixUniqueIn H0 (Subgroup.centralizer {tbw}) wH0 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  set C : Subgroup Gmat := Subgroup.centralizer ({tbw} : Set Gmat) with hC
  have hT := card_cent_H0_ge I.hker (wH_sq hB) (QQ ⊓ Subgroup.centralizer ({wH0} : Set Gmat))
    inf_le_left inf_le_right
  have hlow : 2 ^ 14 * 3 ^ 9 * 5 ≤
      Nat.card ↥(Subgroup.centralizer ({wH0} : Set Gmat) ⊓ (H0 : Subgroup Gmat)) := by
    have h243 : 3 ^ 5 * 6635520 ≤ Nat.card ↥(QQ ⊓ Subgroup.centralizer ({wH0} : Set Gmat)) *
        Nat.card ↥(Subgroup.centralizer ({rhoH0 ⟨wH0, wH0_mem hB⟩} :
          Set (GL (Fin 12) (ZMod 3))) ⊓ rhoH0.range) := Nat.mul_le_mul (card_CQw_ge hB) hCw
    calc 2 ^ 14 * 3 ^ 9 * 5 = 3 ^ 5 * 6635520 := by norm_num
      _ ≤ _ := h243
      _ ≤ _ := hT
  have hup := card_centralizer_wH0_le hB
  have hle : Subgroup.centralizer ({wH0} : Set Gmat) ⊓ (H0 : Subgroup Gmat) ≤
      Subgroup.centralizer ({wH0} : Set Gmat) ⊓ C := inf_le_inf_left _ H0_sub_C
  have heq : Subgroup.centralizer ({wH0} : Set Gmat) ⊓ (H0 : Subgroup Gmat) =
      Subgroup.centralizer ({wH0} : Set Gmat) ⊓ C :=
    Subgroup.eq_of_le_of_card_ge hle (hup.trans hlow)
  have hcent : Subgroup.centralizer ({wH0} : Set Gmat) ⊓ C ≤ H0 := by
    intro g hg
    rw [← heq] at hg
    exact (Subgroup.mem_inf.1 hg).2
  refine fixUniqueIn_of_centralizer H0_sub_C hcent ?_
  intro a ha hy
  set y : Gmat := a⁻¹ * wH0 * a with hyd
  let yH : H0 := ⟨y, hy⟩
  let wH : H0 := ⟨wH0, wH0_mem hB⟩
  have hyy : yH * yH = 1 := by
    apply Subtype.ext
    show y * y = 1
    calc y * y = a⁻¹ * (wH0 * wH0) * a := by rw [hyd]; group
      _ = 1 := by rw [wH0_sq]; group
  have hy1 : yH ≠ 1 := by
    intro h1
    have h0 : y = 1 := congrArg Subtype.val h1
    have : wH0 = 1 := by
      have e : wH0 = a * y * a⁻¹ := by rw [hyd]; group
      rw [e, h0]; group
    have h3 := actMat_wH0 hB
    rw [this, tbCommData.actMat_one] at h3
    have h4 : (wMat : Matrix (Fin 12) (Fin 12) (ZMod 3)) ≠ 1 := by decide +kernel
    exact h4 h3.symm
  have hρ2 := orderOf_rho_two I.hker hyy hy1
  have hmem : rhoH0 yH ∈ rhoH0.range := ⟨yH, rfl⟩
  rcases I.hcls (rhoH0 yH) hmem hρ2 with ⟨-, hA⟩ | ⟨-, ⟨h, hh, hA⟩⟩ | h8
  · -- `-1`: y is `H0`-conjugate to zH0, centralizer too big
    exfalso
    obtain ⟨c, -, e⟩ := fuse I.hker (zH_sq hB) hyy (by rw [hA, rho_zH_neg hB])
    have hcC : (c : Gmat) ∈ C := H0_sub_C c.2
    have hyc : (c : Gmat)⁻¹ * y * c = zH0 := congrArg Subtype.val e
    have h1 := card_cent_conj_ge C zH0 y (c : Gmat)⁻¹ (C.inv_mem hcC)
      (by rw [inv_inv, ← hyc]; group)
    have h2 := card_cent_conj_leC C wH0 y a ha rfl
    have h3' : Nat.card ↥(Subgroup.centralizer ({wH0} : Set Gmat) ⊓ C) ≤ 2 ^ 14 * 3 ^ 9 * 5 :=
      card_centralizer_wH0_le hB
    have h4 : 6 * 448345497600 ≤ Nat.card ↥(Subgroup.centralizer ({zH0} : Set Gmat) ⊓ C) :=
      card_cent_zC_ge hB I.hker I.hcard
    omega
  · -- same class
    obtain ⟨h₀, rfl⟩ := hh
    obtain ⟨d, hd⟩ := H0_conj_of_rho I.hker (wH_sq hB) hyy h₀ hA
    exact ⟨(d : Gmat), d.2, by simpa using congrArg Subtype.val hd⟩
  · exfalso
    obtain ⟨h₀, hh₀, hA⟩ := I.hcls8 _ hmem hρ2 h8
    obtain ⟨h₁, rfl⟩ := hh₀
    obtain ⟨d, hd⟩ := H0_conj_of_rho I.hker (uH_sq hB) hyy h₁ hA
    have hyu : y = (d : Gmat)⁻¹ * uH0 * (d : Gmat) := by
      have := congrArg Subtype.val hd
      simpa using this
    have hyx : y = (a⁻¹ * (gw hwN)⁻¹) * xGmat * (a⁻¹ * (gw hwN)⁻¹)⁻¹ := by
      rw [hyd, wH0_eq_conj]; group
    refine not_u_and_x uH0 y xGmat (a⁻¹ * (gw hwN)⁻¹) (d : Gmat)⁻¹ I.h2A ?_ hyx natCard_cent_xGmat
    rw [hyu]; simp

end CFSG.LeanEval.Ore.M3B
