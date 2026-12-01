module

public import LeanEval.Ore.GroupTheory.Centralizer
public import LeanEval.Ore.Sporadic.MLoc.BigPair.GmatInputs
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Block13_17
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Words17
public import LeanEval.Ore.Sporadic.MLoc.BigPair.NoComm7_29
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import LeanEval.Ore.Sporadic.MLoc.BigPair.HeNoComm7_17

/-!
# `cent17_not_dvd_49` (leaf of `P13_17.lean`)

Let `y` have order `17` and suppose `49 ∣ |C(y)|`. A Sylow `7`-subgroup `P` of `C(y)` has a central
element `z` of order `7`; `P ≤ C(z) ∩ C(y)`.

* `z` in class `7B`: `R = O₇(C(z))` has `|R| ∣ 7⁶`, `C_C(R) ≤ R`, and `17 ∤ |GL_n(7)|` (`n ≤ 6`),
  so an element of order `17` of `C(z)` would lie in `R`, absurd.
* `z` in class `7A`: `C(z) = 7 × He`, and `He` has no element of order `119`
  (`sevenA_cent17_not_dvd_49`, sorried sub-lemma).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster.Generated (Gmat)
open CFSG.Open CFSG.Monster.Generated CFSG.Monster.Existence
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus (monsterSevenClasses)
open CFSG.HardMathSupport.Dickson.I271.TabMSeven
open CFSG.AGLEmbedding.Norton.MON5_7

/-- A `7`-group `R` of order not divisible by `7^7` admits no nontrivial automorphism of
order dividing `17`. -/
theorem eq_one_of_pow_17 {R : Type*} [Group R] [Finite R] (hR : IsPGroup 7 R)
    (h7 : ¬ 7 ^ 7 ∣ Nat.card R) {τ : MulAut R} (hτ : τ ^ 17 = 1) : τ = 1 := by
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
    have : orderOf τ ∣ 17 := orderOf_dvd_of_pow_eq_one hτ
    exact Nat.Coprime.coprime_dvd_right this (by norm_num)
  have hf : CFSG.Walter.Huppert.frattiniAut R τ ≠ 1 := fun h =>
    hne (CFSG.Walter.Huppert.eq_one_of_frattiniAut_eq_one hR hcop h)
  have hp17 : (CFSG.Walter.Huppert.frattiniAut R τ) ^ 17 = 1 := by rw [← map_pow, hτ, map_one]
  have hord : orderOf (CFSG.Walter.Huppert.frattiniAut R τ) = 17 := by
    have := (Nat.dvd_prime (by norm_num : Nat.Prime 17)).1 (orderOf_dvd_of_pow_eq_one hp17)
    rcases this with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hf
    · exact h
  haveI : Finite (R ⧸ frattini R) := inferInstance
  have hdvd := CFSG.LinearAlgebra.CoprimeActions.BinarySmallAutomorphismOddRank.card_mulAut_dvd_GL
    (p := 7) (E := R ⧸ frattini R) hd
  have h17 : 17 ∣ Nat.card (MulAut (R ⧸ frattini R)) := by
    rw [← hord]; exact orderOf_dvd_natCard _
  have := h17.trans hdvd
  interval_cases d <;> revert this <;> decide

-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 1600000 in
/-- an element of order `17` does not centralise an element `z` of order `7` in class `7B` -/
theorem not_commute_sevenB_17 {z y : Gmat} (hz : orderOf z = 7) (hzG : IsConj z zG)
    (hy : orderOf y = 17) : z * y ≠ y * z := by
  intro hc
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  set C := Subgroup.centralizer ({z} : Set Gmat) with hC
  haveI : (CFSG.pCore 7 C).Normal := CFSG.pCore_normal
  have hyC : y ∈ C := Subgroup.mem_centralizer_singleton_iff.2 hc.symm
  set c : C := ⟨y, hyC⟩ with hcdef
  have hc17 : c ^ 17 = 1 := by
    apply Subtype.ext; simp [hcdef, ← hy, pow_orderOf_eq_one]
  have hcord : orderOf c = 17 := by rw [← Subgroup.orderOf_coe]; exact hy
  have hR := CFSG.pCore_isPGroup (p := 7) (G := C)
  have hcard : ¬ 7 ^ 7 ∣ Nat.card (CFSG.pCore 7 C) := fun h =>
    not_seven_pow_seven_dvd_card_Gmat
      (h.trans ((Subgroup.card_subgroup_dvd_card _).trans (Subgroup.card_subgroup_dvd_card C)))
  have hτ : (MulAut.conjNormal (H := CFSG.pCore 7 C) c) ^ 17 = 1 := by
    rw [← map_pow, hc17, map_one]
  have h1 := eq_one_of_pow_17 hR hcard hτ
  have hmem : c ∈ CFSG.pCore 7 C := by
    refine centralizer_pCore_of_isConj hz hzG c ?_
    intro r hr
    have := congrArg (fun σ : MulAut (CFSG.pCore 7 C) => (σ ⟨r, hr⟩ : C)) h1
    have key : c * r * c⁻¹ = r := by simpa [MulAut.conjNormal_apply] using this
    exact mul_inv_eq_iff_eq_mul.1 key
  obtain ⟨m, hm⟩ := hR ⟨c, hmem⟩
  have : orderOf (⟨c, hmem⟩ : CFSG.pCore 7 C) = 17 := by
    rw [← Subgroup.orderOf_coe]; exact hcord
  have h2 : 17 ∣ 7 ^ m := this ▸ orderOf_dvd_of_pow_eq_one hm
  have := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 17) h2)
  omega

/-- **7A core**: for `y ∈ He ≤ C(dG)` of order `17`, `49 ∤ |C(dG) ∩ C(y)|`. -/
theorem sevenA_core_mem {y : Gmat} (hy : orderOf y = 17)
    (hyH : y ∈ Subgroup.closure ({heAG, heBG} : Set Gmat)) :
    ¬ 49 ∣ Nat.card ↥(Subgroup.centralizer ({dG} : Set Gmat) ⊓
      Subgroup.centralizer ({y} : Set Gmat)) := by
  intro h49
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨hHk, ⟨e⟩⟩ := tabMSeven_he_le_cent_dG
  set H : Subgroup Gmat := Subgroup.closure ({heAG, heBG} : Set Gmat) with hH
  set C : Subgroup Gmat := Subgroup.centralizer ({dG} : Set Gmat) with hC
  set K : Subgroup Gmat := C ⊓ Subgroup.centralizer ({y} : Set Gmat) with hK
  have hcardH : Nat.card ↥H = 4030387200 :=
    (Nat.card_congr e.toEquiv).trans CFSG.Sporadic.HeldB.card_heP
  have hKC : K ≤ C := inf_le_left
  have hr7 : H.relIndex C = 7 := by
    have h := Subgroup.relIndex_mul_card (H := H) (K := C)
    rw [inf_of_le_left hHk, hcardH, card_cent_dG] at h
    omega
  have hrK : H.relIndex K ≤ 7 := hr7 ▸ Subgroup.relIndex_le_of_le_right hKC (by omega)
  have hKm := Subgroup.relIndex_mul_card (H := H) (K := K)
  have hKpos : 0 < Nat.card ↥K := Nat.card_pos
  have hrpos : 0 < H.relIndex K := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hKm; omega)
  have h7m : 7 ∣ Nat.card ↥(H ⊓ K :) := by
    by_contra hnd
    have hcop : Nat.Coprime 49 (Nat.card ↥(H ⊓ K :)) := by
      have : Nat.Coprime 7 (Nat.card ↥(H ⊓ K :)) := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hnd
      simpa using this.pow_left 2
    have : 49 ∣ H.relIndex K * Nat.card ↥(H ⊓ K :) := hKm ▸ h49
    have := hcop.dvd_of_dvd_mul_right this
    have := Nat.le_of_dvd hrpos this
    omega
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 7 h7m
  have hxH : (x : Gmat) ∈ H := (Subgroup.mem_inf.1 x.2).1
  have hxK : (x : Gmat) ∈ Subgroup.centralizer ({y} : Set Gmat) :=
    (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 x.2).2).2
  have hxo : orderOf (x : Gmat) = 7 := by rw [Subgroup.orderOf_coe]; exact hx
  let E : H ≃* CFSG.Sporadic.He.J := e.trans CFSG.Sporadic.HeldB.heJEquivP.symm
  let wH : H := ⟨x, hxH⟩
  let yH : H := ⟨y, hyH⟩
  have hw : orderOf (E wH) = 7 := by
    rw [MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe]; exact hxo
  have hyo : orderOf (E yH) = 17 := by
    rw [MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe]; exact hy
  refine CFSG.LeanEval.Ore.M.BigPair.J_noComm_7_17 hw hyo ?_
  rw [← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  exact Subgroup.mem_centralizer_singleton_iff.1 hxK

/-- **7A part** (`C(z) = 7 × He` and `He` has no element of order `119`): for `z` of
class `7A` commuting with `y` of order `17`, `49 ∤ |C(z) ∩ C(y)|`. -/
theorem sevenA_cent17_not_dvd_49 {z y : Gmat} (hz : orderOf z = 7) (hzG : IsConj z dG)
    (hy : orderOf y = 17) (hc : z * y = y * z) :
    ¬ 49 ∣ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
      Subgroup.centralizer ({y} : Set Gmat)) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨c, hc'⟩ := isConj_iff.1 hzG
  rw [← CFSG.LeanEval.Ore.GroupTheory.card_inf_centralizer_conj c z y, hc']
  -- now `y` replaced by a conjugate, still commuting with `dG`
  set y1 := c * y * c⁻¹ with hy1
  have hy1o : orderOf y1 = 17 := by rw [hy1, CFSG.LeanEval.Ore.GroupTheory.orderOf_conj_mul_inv]; exact hy
  have hcom1 : dG * y1 = y1 * dG := by
    rw [← hc', hy1]
    calc c * z * c⁻¹ * (c * y * c⁻¹) = c * (z * y) * c⁻¹ := by group
      _ = c * (y * z) * c⁻¹ := by rw [hc]
      _ = _ := by group
  -- reduce to `y1 ∈ He` by conjugating inside `C(dG)`
  obtain ⟨hHk, ⟨e⟩⟩ := tabMSeven_he_le_cent_dG
  set H : Subgroup Gmat := Subgroup.closure ({heAG, heBG} : Set Gmat) with hH
  set C : Subgroup Gmat := Subgroup.centralizer ({dG} : Set Gmat) with hC
  have hcardC : Nat.card ↥C = 7 * 4030387200 := card_cent_dG
  let E : H ≃* CFSG.Sporadic.He.J := e.trans CFSG.Sporadic.HeldB.heJEquivP.symm
  let hh : H := E.symm (CFSG.Sporadic.He.a * CFSG.Sporadic.He.b)
  have hho : orderOf hh = 17 := by
    rw [MulEquiv.orderOf_eq]; exact CFSG.Sporadic.He.orderOf_ab
  let hC' : C := ⟨hh, hHk hh.2⟩
  have hC'o : orderOf hC' = 17 := by
    rw [← Subgroup.orderOf_coe]
    change orderOf (hh : Gmat) = 17
    rw [Subgroup.orderOf_coe]; exact hho
  let yC : C := ⟨y1, Subgroup.mem_centralizer_singleton_iff.2 hcom1.symm⟩
  have hyC : orderOf yC = 17 := by
    rw [← Subgroup.orderOf_coe]; exact hy1o
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  haveI : Finite C := inferInstance
  obtain ⟨g, hg⟩ := CFSG.LeanEval.Ore.GroupTheory.exists_conj_mem_zpowers_prime hyC hC'o
    (by rw [hcardC]; norm_num)
  have hgd : (g : Gmat) * dG = dG * g := (Subgroup.mem_centralizer_singleton_iff.1 g.2)
  have hy2 : (g : Gmat)⁻¹ * y1 * g ∈ H := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hg
    have := congrArg (fun t : C => (t : Gmat)) hm
    simp only [Subgroup.coe_zpow, Subgroup.coe_mul, Subgroup.coe_inv] at this
    rw [← this]
    exact zpow_mem hh.2 m
  have hd2 : (g : Gmat)⁻¹ * dG * ((g : Gmat)⁻¹)⁻¹ = dG := by
    rw [inv_inv]
    calc (g : Gmat)⁻¹ * dG * g = (g : Gmat)⁻¹ * (dG * g) := by group
      _ = (g : Gmat)⁻¹ * (g * dG) := by rw [hgd]
      _ = dG := by group
  have h3 := CFSG.LeanEval.Ore.GroupTheory.card_inf_centralizer_conj ((g : Gmat)⁻¹) dG y1
  rw [hd2, inv_inv] at h3
  rw [← h3]
  refine sevenA_core_mem ?_ hy2
  rw [inv_inv] at *
  have := CFSG.LeanEval.Ore.GroupTheory.orderOf_conj_mul_inv ((g : Gmat)⁻¹) y1
  rw [inv_inv] at this
  rw [this]; exact hy1o

-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 1600000 in
/-- `49 ∤ |C(y)|` for `y` of order 17. -/
theorem cent17_not_dvd_49 (y : Gmat) (hy : orderOf y = 17) :
    ¬ 49 ∣ Nat.card (Subgroup.centralizer ({y} : Set Gmat)) := by
  intro h49
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  set Q := Subgroup.centralizer ({y} : Set Gmat) with hQ
  obtain ⟨P⟩ := Sylow.nonempty (G := Q) (p := 7)
  -- the Sylow 7-subgroup has order divisible by 49
  have hPcard : 49 ∣ Nat.card (P : Subgroup Q) := by
    rw [Sylow.card_eq_multiplicity]
    have h1 : 7 ^ 2 ∣ Nat.card Q := by simpa using h49
    have h2 : 2 ≤ (Nat.card Q).factorization 7 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) Nat.card_pos.ne').1 h1
    simpa [Nat.factorization_def _ (by norm_num : Nat.Prime 7)] using
      (pow_dvd_pow 7 h2 : 7 ^ 2 ∣ 7 ^ (Nat.card Q).factorization 7)
  have hPp : IsPGroup 7 (P : Subgroup Q) := P.isPGroup'
  have hnt : Nontrivial (P : Subgroup Q) := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    have := Nat.le_of_dvd Nat.card_pos hPcard
    have h1 : Nat.card (P : Subgroup Q) ≠ 1 := fun h => by rw [h] at hPcard; omega
    have := Nat.card_pos (α := (P : Subgroup Q))
    omega
  haveI := hPp.center_nontrivial
  have hZp : IsPGroup 7 (Subgroup.center (P : Subgroup Q)) := hPp.to_subgroup _
  have hZ7 : 7 ∣ Nat.card (Subgroup.center (P : Subgroup Q)) := by
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 hZp
    have hlt : 1 < Nat.card (Subgroup.center (P : Subgroup Q)) :=
      Finite.one_lt_card_iff_nontrivial.2 inferInstance
    rw [hn] at hlt ⊢
    rcases n with _ | n
    · simp at hlt
    · exact dvd_pow_self 7 (Nat.succ_ne_zero n)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 7 hZ7
  set zq : Q := ((x : (P : Subgroup Q)) : Q) with hzq
  set z : Gmat := (zq : Gmat) with hzdef
  have hz : orderOf z = 7 := by
    rw [hzdef, hzq, Subgroup.orderOf_coe, Subgroup.orderOf_coe, Subgroup.orderOf_coe]
    exact hx
  have hzy : z * y = y * z := by
    have := (Subgroup.mem_centralizer_singleton_iff.1 zq.2)
    exact this
  -- `P` lies in `C(z) ⊓ C(y)`
  set P' : Subgroup Gmat := (P : Subgroup Q).map Q.subtype with hP'
  have hP'le : P' ≤ Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({y} : Set Gmat) := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := Subgroup.mem_map.1 hg
    refine ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    · have hcomm := Subgroup.mem_center_iff.1 x.2 ⟨p, hp⟩
      have := congrArg (fun w : (P : Subgroup Q) => ((w : Q) : Gmat)) hcomm
      simpa [hzdef, hzq] using this
    · exact Subgroup.mem_centralizer_singleton_iff.1 p.2
  have hcardP' : Nat.card P' = Nat.card (P : Subgroup Q) :=
    (Nat.card_congr (Subgroup.equivMapOfInjective _ Q.subtype Q.subtype_injective).toEquiv).symm
  have h49' : 49 ∣ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
      Subgroup.centralizer ({y} : Set Gmat)) :=
    hcardP' ▸ hPcard |>.trans (Subgroup.card_dvd_of_le hP'le)
  rcases monsterSevenClasses z hz with h | h
  · exact sevenA_cent17_not_dvd_49 hz h hy hzy h49'
  · exact not_commute_sevenB_17 hz h hy hzy

end CFSG.LeanEval.Ore.M.BigPair
