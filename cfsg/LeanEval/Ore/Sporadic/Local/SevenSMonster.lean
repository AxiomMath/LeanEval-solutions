module

public import LeanEval.Ore.Sporadic.Local.SevenSAssembly
public import LeanEval.Ore.Sporadic.MLoc.Defs
public import LeanEval.Ore.Sporadic.MLoc.SevenExp
public import LeanEval.Ore.Sporadic.Local.NormalPLe
public import LeanEval.Ore.Sporadic.M7S.Facts
public import CFSG.LocalAnalysis.AGL81I.Section3.ThreeNineSporMLocal
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMSevenShape
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMSevenZCent
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMSevenQ

/-!
# 7S for the Monster

Instantiates the 7S assembly in `Gmat`: all order-7 elements in the relevant class are conjugate to
`zG` (`qZG_isConj_zG`, using the census of 7-classes), centralisers of involutions have order
prime to `7³` (`not_seven_cube_dvd_card_cent_invol`), `C_C(R) ≤ R` for `R = O₇(C(z))`
(`centralizer_pCore_of_isConj`), `C_R(w) ≤ ⟨z⟩` (`hfix_of_y`), and finally 7S-7
(`exists_involution_commute_of_sevenB`): every element of the Monster with a 7B power commutes
with an involution.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated (Gmat)
open CFSG.AGLEmbedding.Norton.MON5_7 (dG zG tG)
open CFSG.HardMathSupport.Dickson.I271.TabMSeven
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance (orderOf_dG orderOf_zG orderOf_tG
  isTwoBCentralizer_tG)
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus (monsterSevenClasses)

/-- The Monster elements `qZG` and `zG` of order 7 are conjugate. -/
theorem qZG_isConj_zG : IsConj qZG zG := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨hcls, h2A, h2B, hG5⟩ := gmat_seven_bounds
  obtain ⟨hHk, ⟨e⟩⟩ := tabMSeven_he_le_cent_dG
  obtain ⟨hcard, htA, huB, h2Bd⟩ :=
    tabMSeven_sevenA_facts hePE8 hcls h2A h2B hG5 orderOf_dG hHk e
  rcases monsterSevenClasses qZG orderOf_qZG with h | h
  · exfalso
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    have huo : orderOf (c * tG * c⁻¹) = 2 := by rw [orderOf_conj_eq, orderOf_tG]
    have hud : c * tG * c⁻¹ * dG = dG * (c * tG * c⁻¹) := by
      rw [← hc]
      exact Commute.conj qZG_comm_tG.symm c
    have huc : Nat.card ↥(Subgroup.centralizer ({c * tG * c⁻¹} : Set Gmat)) =
        CFSG.Monster.Existence.twoBCentralizerOrder := by
      rw [card_centralizer_conj]
      exact isTwoBCentralizer_tG.2.2.2.2.1
    have hf' : c * qFG * c⁻¹ ∈ Subgroup.centralizer ({c * tG * c⁻¹} : Set Gmat) ⊓
        Subgroup.centralizer ({dG} : Set Gmat) := by
      refine ⟨Subgroup.mem_centralizer_singleton_iff.2 (Commute.conj qFG_comm_tG c),
        Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
      rw [← hc]
      exact Commute.conj qZG_comm_qFG.symm c
    have h5 := Subgroup.orderOf_dvd_natCard _ hf'
    rw [h2Bd _ huo hud huc, orderOf_conj_eq, orderOf_qFG] at h5
    norm_num at h5
  · exact h

/-- Every involution of `Gmat` has centraliser order not divisible by `7 ^ 3`. -/
theorem not_seven_cube_dvd_card_cent_invol {w : Gmat} (hw : orderOf w = 2) :
    ¬ 7 ^ 3 ∣ Nat.card (Subgroup.centralizer ({w} : Set Gmat) : Subgroup Gmat) := by
  rcases gmat_seven_bounds.1 w hw with h | h <;> rw [h]
  · unfold CFSG.Open.monsterBabyOrder; norm_num
  · unfold CFSG.Monster.Existence.twoBCentralizerOrder; norm_num

/-- **7S-6 (involution-agnostic).** `K = C(z) ⊓ C(w)`; given non-commuting `y₁, y₂ ∈ K` of
order `7`, every `7`-subgroup of `K` normalised by `K` lies in `⟨z⟩`. -/
theorem normal_seven_le_zpowers_gen {z w y₁ y₂ : Gmat} (hz : orderOf z = 7) (hw : orderOf w = 2)
    (hzw : Commute z w) (hy₁z : Commute z y₁) (hy₂z : Commute z y₂)
    (hy₁t : Commute w y₁) (hy₂t : Commute w y₂)
    (hy₁ : orderOf y₁ = 7) (hy₂ : orderOf y₂ = 7) (h12 : ¬ Commute y₁ y₂)
    (N : Subgroup Gmat)
    (hNK : N ≤ Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({w} : Set Gmat))
    (hnorm : ∀ k ∈ Subgroup.centralizer ({z} : Set Gmat) ⊓
      Subgroup.centralizer ({w} : Set Gmat), ∀ n ∈ N, k * n * k⁻¹ ∈ N)
    (hN : IsPGroup 7 N) : N ≤ Subgroup.zpowers z := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  set K : Subgroup Gmat := Subgroup.centralizer ({z} : Set Gmat) ⊓
    Subgroup.centralizer ({w} : Set Gmat) with hK
  have hKC : Nat.card K ∣ Nat.card (Subgroup.centralizer ({w} : Set Gmat) : Subgroup Gmat) :=
    Subgroup.card_dvd_of_le inf_le_right
  have hcard : ¬ 7 ^ 3 ∣ Nat.card K := fun h =>
    not_seven_cube_dvd_card_cent_invol hw (h.trans hKC)
  have memK : ∀ {y : Gmat}, Commute z y → Commute w y → y ∈ K := fun {y} h1 h2 =>
    ⟨Subgroup.mem_centralizer_singleton_iff.mpr h1.symm.eq,
      Subgroup.mem_centralizer_singleton_iff.mpr h2.symm.eq⟩
  have hzK : z ∈ K := memK (Commute.refl _) hzw.symm
  exact normal_pGroup_le_zpowers_of_le K hcard hzK (memK hy₁z hy₁t) (memK hy₂z hy₂t)
    hz hy₁ hy₂ hy₁z hy₂z h12 N hNK hnorm hN

/-- `C_C(R) ≤ R` for `C = C(z)`, `R = O₇(C)`, for `z` of order 7 in the class of `zG`. -/
theorem centralizer_pCore_of_isConj {z : Gmat} (hz : orderOf z = 7) (hzG : IsConj z zG) :
    ∀ x : Subgroup.centralizer ({z} : Set Gmat),
      (∀ r ∈ CFSG.pCore 7 (Subgroup.centralizer ({z} : Set Gmat)), x * r = r * x) →
        x ∈ CFSG.pCore 7 (Subgroup.centralizer ({z} : Set Gmat)) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hsimple : IsSimpleGroup (CFSG.Blueprint.NativeSporadic.Carrier .M) :=
    CFSG.Blueprint.NativeSporadic.MonsterModel.isSimpleGroup_y443Derived
  obtain ⟨f⟩ := CFSG.RankThree.PartOne.SPOR.mulEquiv_Gmat_of_simple
    (MulEquiv.refl (CFSG.Blueprint.NativeSporadic.Carrier .M))
  have h76 : 7 ^ 6 ∣ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat)) := by
    rw [CFSG.HardMathSupport.Dickson.I271.TabMSeven.card_centralizer_eq_of_isConj hzG]
    exact CFSG.HardMathSupport.Dickson.I271.TabMSeven.seven_pow_dvd_card_cent_zG
  have hF1 := CFSG.LocalAnalysis.AGL81I.Section3.SporBig.bmPCentralF1At_of_seven_central_M
    (L := Gmat) f.symm hz h76
  intro x hx
  have hmem : (x : Gmat) ∈ CFSG.StandardType.SporadicShape.BMOpCent 7 z := by
    refine hF1.2.2.2 ⟨x.2, Subgroup.mem_centralizer_iff.2 ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact congrArg Subtype.val (hx y hy).symm
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 hmem
  have : y = x := Subtype.ext hyx
  rwa [this] at hy

/-- 7S-6 consequence: `C_R(w) ≤ ⟨z⟩` for `R = O₇(C(z))`, from the 7S-5 data `y₁, y₂`. -/
theorem hfix_of_y {z w y₁ y₂ : Gmat} (hz : orderOf z = 7) (hw : orderOf w = 2)
    (hzw : Commute z w) (hy₁z : Commute z y₁) (hy₂z : Commute z y₂)
    (hy₁t : Commute w y₁) (hy₂t : Commute w y₂)
    (hy₁ : orderOf y₁ = 7) (hy₂ : orderOf y₂ = 7) (h12 : ¬ Commute y₁ y₂) :
    ∀ r ∈ CFSG.pCore 7 (Subgroup.centralizer ({z} : Set Gmat)),
      (r : Gmat) * w = w * r → (r : Gmat) ∈ Subgroup.zpowers z := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  set C := Subgroup.centralizer ({z} : Set Gmat) with hC
  intro r hr hrt
  haveI : (CFSG.pCore 7 C).Normal := CFSG.pCore_normal
  let N : Subgroup Gmat :=
    (CFSG.pCore 7 C).map C.subtype ⊓ Subgroup.centralizer ({w} : Set Gmat)
  have hcent : ∀ x : Gmat, x ∈ Subgroup.centralizer ({w} : Set Gmat) ↔ w * x = x * w := by
    intro x; rw [Subgroup.mem_centralizer_singleton_iff]; constructor <;> intro h <;> exact h.symm
  have hrN : (r : Gmat) ∈ N := ⟨⟨r, hr, rfl⟩, (hcent _).2 hrt.symm⟩
  refine (normal_seven_le_zpowers_gen hz hw hzw hy₁z hy₂z hy₁t hy₂t hy₁ hy₂ h12 N ?_ ?_ ?_) hrN
  · rintro n ⟨⟨c, hc, rfl⟩, hn⟩
    exact ⟨c.2, hn⟩
  · rintro k ⟨hkC, hkT⟩ n ⟨⟨c, hc, rfl⟩, hn⟩
    refine ⟨⟨(⟨k, hkC⟩ : C) * c * (⟨k, hkC⟩ : C)⁻¹, ?_, rfl⟩, ?_⟩
    · exact (inferInstance : (CFSG.pCore 7 C).Normal).conj_mem c hc ⟨k, hkC⟩
    · have hwk : Commute w k := (Subgroup.mem_centralizer_singleton_iff.1 hkT).symm
      have hwc : Commute w (c : Gmat) := (Subgroup.mem_centralizer_singleton_iff.1 hn).symm
      exact Subgroup.mem_centralizer_singleton_iff.2 ((hwk.mul_right hwc).mul_right hwk.inv_right).eq.symm
  · intro x
    obtain ⟨⟨c, hc, hcx⟩, -⟩ := x.2
    obtain ⟨m, hm⟩ := (CFSG.pCore_isPGroup (p := 7) (G := C)) ⟨c, hc⟩
    refine ⟨m, Subtype.ext ?_⟩
    have := congrArg (fun y : CFSG.pCore 7 C => ((y : C) : Gmat)) hm
    simp only [Subgroup.coe_pow, Subgroup.coe_one] at this ⊢
    rw [← hcx]
    exact this

/-- **7S-7 (Monster, generic in `z, w`).** -/
theorem exists_involution_commute_of_sevenB_gen {z w y₁ y₂ : Gmat} (hz : orderOf z = 7)
    (hzG : IsConj z zG) (hw : orderOf w = 2) (hzw : Commute z w)
    (hy₁z : Commute z y₁) (hy₂z : Commute z y₂) (hy₁t : Commute w y₁) (hy₂t : Commute w y₂)
    (hy₁ : orderOf y₁ = 7) (hy₂ : orderOf y₂ = 7) (h12 : ¬ Commute y₁ y₂)
    (g : Gmat) (h7 : 7 ∣ orderOf g) (hB : IsConj (g ^ (orderOf g / 7)) zG) :
    ∃ w' : Gmat, orderOf w' = 2 ∧ w' * g = g * w' := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have h49 : ¬ 49 ∣ orderOf g := by
    rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact (orderOf_pos g).ne' (by simpa using hk)
    have hy : orderOf (g ^ k) = 49 := by
      rw [orderOf_pow_of_dvd hk0 ⟨49, by rw [hk]; ring⟩, hk]
      simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk0), mul_comm]
    have h := CFSG.LeanEval.Ore.MLoc.orderOf_dvd_seven_of_sevenPower (g ^ k)
      ⟨2, by rw [hy]; norm_num⟩
    rw [hy] at h
    omega
  exact exists_involution_commute_of_sevenB_generic z w hz hw hzw.symm.eq
    (centralizer_pCore_of_isConj hz hzG)
    (hfix_of_y hz hw hzw hy₁z hy₂z hy₁t hy₂t hy₁ hy₂ h12) g h7 h49 (hB.trans hzG.symm)

/-- **7S-7.** Every element of the Monster with a 7B power commutes with an involution. -/
theorem exists_involution_commute_of_sevenB
    (g : Gmat) (h7 : 7 ∣ orderOf g) (hB : IsConj (g ^ (orderOf g / 7)) zG) :
    ∃ w : Gmat, orderOf w = 2 ∧ w * g = g * w := by
  obtain ⟨hw, hwz, hy1, hy2, hy1z, hy2z, hy1w, hy2w, h12⟩ := CFSG.LeanEval.Ore.M7S.s75
  have hg5 : IsConj (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus.gq 5) zG :=
    CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus.isConj_gq_five
  have hz : orderOf (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus.gq 5)
      = 7 := by
    obtain ⟨c, hc⟩ := isConj_iff.1 hg5
    rw [← orderOf_zG, ← hc]
    exact (MulEquiv.orderOf_eq (MulAut.conj c) _).symm
  exact exists_involution_commute_of_sevenB_gen hz hg5 hw hwz.symm hy1z.symm hy2z.symm
    hy1w.symm hy2w.symm hy1 hy2 (fun h => h12 h.eq) g h7 hB

/-- The 7B row of `H_Excl`: an element with odd-order centraliser has no 7B power. -/
theorem noInvol_not_sevenB :
    ∀ g : Gmat, NoInvol g → ¬ (7 ∣ orderOf g ∧ IsConj (g ^ (orderOf g / 7)) zG) := by
  rintro g hg ⟨h7, hB⟩
  obtain ⟨w, hw, hc⟩ := exists_involution_commute_of_sevenB g h7 hB
  exact hg w hw hc

end CFSG.LeanEval.Ore.M
