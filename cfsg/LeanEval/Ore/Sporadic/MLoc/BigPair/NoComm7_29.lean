module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.GmatInputs
public import LeanEval.Ore.Sporadic.Local.SevenSMonster
public import CFSG.Walter.Cited.HuppertBasic
public import CFSG.GroupTheory.FrattiniQuotient
public import CFSG.LinearAlgebra.CoprimeActions.BinarySmallAutomorphismOddRank
public import CFSG.HardMathSupport.Dickson.BMRows.CensusM7

/-!
# BigPair: no element of order 7 commutes with one of order 29
Input of `h13_29_Gmat` (`GmatAsm.lean`).

* 7A: `|C(7A)| = 7 |He|`, prime to 29.
* 7B: `R = O₇(C(z))` has `C_C(R) ≤ R` and `|R| ∣ 7^6`; an element of order `29` of `C` acts on
  `R` and (Burnside / Huppert) nontrivially on `R/Φ(R) ≅ 𝔽₇ⁿ`, `n ≤ 6`, but `29 ∤ |GL_n(7)|`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster.Generated (Gmat)
open CFSG.Open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMSeven
  CFSG.AGLEmbedding.Norton.MON5_7
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus (monsterSevenClasses)

/-- `|C(7A)| = 7 · |He|` -/
theorem card_cent_dG : Nat.card ↥(Subgroup.centralizer ({dG} : Set Gmat)) = 7 * 4030387200 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨hcls, h2A, h2B, hG5⟩ := gmat_seven_bounds
  obtain ⟨hHk, ⟨e⟩⟩ := tabMSeven_he_le_cent_dG
  have hE8 : HePE8 := hePE8
  exact (tabMSeven_sevenA_facts hE8 hcls h2A h2B hG5 orderOf_dG hHk e).1

/-- A `7`-group `R` of order not divisible by `7^7` admits no nontrivial automorphism of
order dividing `29`. -/
theorem eq_one_of_pow_29 {R : Type*} [Group R] [Finite R] (hR : IsPGroup 7 R)
    (h7 : ¬ 7 ^ 7 ∣ Nat.card R) {τ : MulAut R} (hτ : τ ^ 29 = 1) : τ = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  by_contra hne
  obtain ⟨hchar, -, -, helem, d, hd, -⟩ := CFSG.GroupTheory.frattini_elementary_quotient hR
  have hd6 : d ≤ 6 := by
    by_contra hlt
    have h1 : 7 ^ 7 ∣ Nat.card (R ⧸ frattini R) := by
      rw [hd]; exact pow_dvd_pow 7 (by omega)
    have h2 : Nat.card (R ⧸ frattini R) ∣ Nat.card R := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini R)]
      exact dvd_mul_right _ _
    exact h7 (h1.trans h2)
  have hcop : Nat.Coprime 7 (orderOf τ) := by
    have : orderOf τ ∣ 29 := orderOf_dvd_of_pow_eq_one hτ
    exact Nat.Coprime.coprime_dvd_right this (by norm_num)
  have hf : CFSG.Walter.Huppert.frattiniAut R τ ≠ 1 := fun h =>
    hne (CFSG.Walter.Huppert.eq_one_of_frattiniAut_eq_one hR hcop h)
  have hp29 : (CFSG.Walter.Huppert.frattiniAut R τ) ^ 29 = 1 := by rw [← map_pow, hτ, map_one]
  have hord : orderOf (CFSG.Walter.Huppert.frattiniAut R τ) = 29 := by
    have := (Nat.dvd_prime (by norm_num : Nat.Prime 29)).1 (orderOf_dvd_of_pow_eq_one hp29)
    rcases this with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hf
    · exact h
  haveI : Finite (R ⧸ frattini R) := inferInstance
  have hdvd := CFSG.LinearAlgebra.CoprimeActions.BinarySmallAutomorphismOddRank.card_mulAut_dvd_GL
    (p := 7) (E := R ⧸ frattini R) hd
  have h29 : 29 ∣ Nat.card (MulAut (R ⧸ frattini R)) := by
    rw [← hord]; exact orderOf_dvd_natCard _
  have := h29.trans hdvd
  interval_cases d <;> revert this <;> decide

theorem not_seven_pow_seven_dvd_card_Gmat : ¬ 7 ^ 7 ∣ Nat.card Gmat := by
  rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
  norm_num [monsterOrder]

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1600000 in
/-- an element of order `29` does not centralise an element `z` of order `7` in class `7B` -/
theorem not_commute_sevenB {z y : Gmat} (hz : orderOf z = 7) (hzG : IsConj z zG)
    (hy : orderOf y = 29) : z * y ≠ y * z := by
  intro hc
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  set C := Subgroup.centralizer ({z} : Set Gmat) with hC
  haveI : (CFSG.pCore 7 C).Normal := CFSG.pCore_normal
  have hyC : y ∈ C := Subgroup.mem_centralizer_singleton_iff.2 hc.symm
  set c : C := ⟨y, hyC⟩ with hcdef
  have hc29 : c ^ 29 = 1 := by
    apply Subtype.ext; simp [hcdef, ← hy, pow_orderOf_eq_one]
  have hcord : orderOf c = 29 := by rw [← Subgroup.orderOf_coe]; exact hy
  have hR := CFSG.pCore_isPGroup (p := 7) (G := C)
  have hcard : ¬ 7 ^ 7 ∣ Nat.card (CFSG.pCore 7 C) := fun h =>
    not_seven_pow_seven_dvd_card_Gmat
      (h.trans ((Subgroup.card_subgroup_dvd_card _).trans (Subgroup.card_subgroup_dvd_card C)))
  have hτ : (MulAut.conjNormal (H := CFSG.pCore 7 C) c) ^ 29 = 1 := by
    rw [← map_pow, hc29, map_one]
  have h1 := eq_one_of_pow_29 hR hcard hτ
  have hmem : c ∈ CFSG.pCore 7 C := by
    refine centralizer_pCore_of_isConj hz hzG c ?_
    intro r hr
    have := congrArg (fun σ : MulAut (CFSG.pCore 7 C) => (σ ⟨r, hr⟩ : C)) h1
    have key : c * r * c⁻¹ = r := by simpa [MulAut.conjNormal_apply] using this
    exact mul_inv_eq_iff_eq_mul.1 key
  obtain ⟨m, hm⟩ := hR ⟨c, hmem⟩
  have : orderOf (⟨c, hmem⟩ : CFSG.pCore 7 C) = 29 := by
    rw [← Subgroup.orderOf_coe]; exact hcord
  have h2 : 29 ∣ 7 ^ m := this ▸ orderOf_dvd_of_pow_eq_one hm
  have := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 29) h2)
  omega

/-- No element of order `7` of the Monster commutes with an element of order `29`
(7A: `|C| = 7|He|`; 7B: `|C| = 7^{1+4}.2A7`). -/
theorem noOrderCommute_Gmat_7_29 : NoOrderCommute Gmat 7 29 := by
  intro x y hx hy hc
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  rcases monsterSevenClasses x hx with h | h
  · have hd := orderOf_dvd_card_cent hc
    rw [hy] at hd
    obtain ⟨c, hc'⟩ := isConj_iff.1 h.symm
    rw [← hc', natCard_centralizer_conj', card_cent_dG] at hd
    norm_num at hd
  · exact not_commute_sevenB hx h hy hc

end CFSG.LeanEval.Ore.M.BigPair
