module

public import LeanEval.Ore.Sporadic.B5B.Defs
public import LeanEval.Ore.Sporadic.B5B.CardC
public import LeanEval.Ore.Sporadic.B5B.CoverGmat
public import LeanEval.Ore.Sporadic.B5B.Parts
public import LeanEval.Ore.Sporadic.MLoc.L5B.Bridge
public import LeanEval.Ore.Sporadic.MLoc.L5B.Witness
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBFive

/-!
# B5B-1: assembly of the `b = 1` case of `hodd5B` from the `Gmat` model

`hodd5B_core`: an element `g` of `C_B(zFive)` of order `2^a·5` (`a ≥ 1`) with `zFive ∈ ⟨g⟩` is a
commutator, given the lifting statement `FiveLift` (a lift of `zFive` is `Gmat`-conjugate to a power of
`gz`) and the `Gmat`-level witnesses `Witness`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.B5B

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal CFSG.Monster.Tri
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.Blueprint CFSG.Monster.B
  CFSG.LeanEval.Ore.BM
open CFSG.LeanEval.Ore.M.C5B CFSG.LeanEval.Ore.M.C5B.Gmat CFSG.LeanEval.Ore.M.L5B
open CFSG.Monster.B.Pinned (zFive)

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

/-- If `o = 2^a · 5` with `a ≥ 1` and `o ∣ N ∣ 2 o`, then `N = 5 · 2^c` with `c ≥ 1`. -/
theorem exists_c_ge_one {o a : ℕ} (ha : 1 ≤ a) (ho : o = 2 ^ a * 5) {N : ℕ} (h1 : o ∣ N)
    (h2 : N ∣ 2 * o) : ∃ c, 1 ≤ c ∧ N = 5 * 2 ^ c := by
  obtain ⟨q, hq⟩ := h1
  have hq2 : q ∣ 2 := by
    have : o * q ∣ o * 2 := by rw [← hq]; rw [mul_comm o 2]; exact h2
    exact (Nat.mul_dvd_mul_iff_left (by rw [ho]; positivity)).1 this
  have hq' : q = 1 ∨ q = 2 := by
    have := Nat.le_of_dvd (by norm_num) hq2
    interval_cases q
    · omega
    · left; rfl
    · right; rfl
  rcases hq' with rfl | rfl
  · exact ⟨a, ha, by rw [hq, ho]; ring⟩
  · exact ⟨a + 1, by omega, by rw [hq, ho]; ring⟩

/-- two elements of order 5 with `z ∈ ⟨u⟩` generate the same subgroup -/
theorem mem_zpowers_of_prime_order {G : Type*} [Group G] {u z : G} (hu : orderOf u = 5)
    (hz : orderOf z = 5) (h : z ∈ Subgroup.zpowers u) : u ∈ Subgroup.zpowers z := by
  have hle : Subgroup.zpowers z ≤ Subgroup.zpowers u := by
    rw [Subgroup.zpowers_le]; exact h
  have hc : Nat.card (Subgroup.zpowers u) ≤ Nat.card (Subgroup.zpowers z) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, hu, hz]
  have hfin : Finite (Subgroup.zpowers u) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [Nat.card_zpowers, hu]; norm_num
  have := Subgroup.eq_of_le_of_card_ge hle hc
  rw [this]; exact Subgroup.mem_zpowers u

/-- lift and split an element `g` of order `2^a·5` with `zFive ∈ ⟨g⟩` -/
theorem lift_split {g : NativeSporadic.B} {a : ℕ} (ha : 1 ≤ a) (hog : orderOf g = 2 ^ a * 5)
    (hzg : zFive ∈ Subgroup.zpowers g) :
    ∃ (gt y h : ↥(cent tGmat)) (c : ℕ), π5 gt = g ∧ 1 ≤ c ∧ gt = y * h ∧ Commute y h ∧
      orderOf y = 5 ∧ orderOf h = 2 ^ c ∧ π5 y ∈ Subgroup.zpowers zFive := by
  haveI : Finite NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  have hz5 : orderOf zFive = 5 := CFSG.Monster.B.Pinned.orderOf_zFive
  obtain ⟨gt, hgt⟩ := π5_surj g
  have h1 : orderOf g ∣ orderOf gt := hgt ▸ orderOf_map_dvd π5 gt
  have hker : gt ^ orderOf g ∈ π5.ker := by
    rw [MonoidHom.mem_ker, map_pow, hgt, pow_orderOf_eq_one]
  have h2 : orderOf gt ∣ 2 * orderOf g := by
    have := sq_eq_one_of_mem_ker hker
    rw [mul_comm]
    exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul]; exact this)
  obtain ⟨c, hc1, hN⟩ := exists_c_ge_one ha hog h1 h2
  obtain ⟨y, h, hyh, hcomm, hyo, hho, hyz, -⟩ := CFSG.LeanEval.Ore.B5B.exists_coprime_parts gt
    (m := 5) (n := 2 ^ c) (by norm_num) (by positivity)
    (Nat.Coprime.pow_right _ (by norm_num)) hN
  refine ⟨gt, y, h, c, hgt, hc1, hyh, hcomm, hyo, hho, ?_⟩
  -- `π5 y ∈ ⟨zFive⟩`
  have hz5' : zFive ^ 5 = 1 := by rw [← hz5]; exact pow_orderOf_eq_one zFive
  have hpv : orderOf (π5 h) ∣ 2 ^ c := by
    rw [← hho]; exact orderOf_map_dvd π5 h
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hpv
  have hg : g = π5 y * π5 h := by rw [← hgt, hyh, map_mul]
  have hcpv : Commute (π5 y) (π5 h) := hcomm.map π5
  have hzy : zFive ∈ Subgroup.zpowers (π5 y) :=
    CFSG.LeanEval.Ore.B5B.mem_zpowers_five_part hg hcpv hk hzg hz5'
  have hy5 : orderOf (π5 y) = 5 := by
    have hpow : (π5 y) ^ 5 = 1 := by rw [← map_pow, ← hyo, pow_orderOf_eq_one, map_one]
    have hne : π5 y ≠ 1 := by
      intro h1
      rw [h1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hzy
      rw [hzy, orderOf_one] at hz5
      omega
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact orderOf_eq_prime hpow hne
  exact mem_zpowers_of_prime_order hy5 hz5 hzy

/-- Reduction of a commuting pair `(y, h)` (orders `5` and `2^c`) in `C(tGmat)` to the representative form `e y h e⁻¹ = gz ^ j · repGm k`, `e tGmat e⁻¹ = gw c5_vpp`, using `FiveLift`. -/
theorem conj_to_vpp (hFL : FiveLift)
    (hcardz : Nat.card (Subgroup.centralizer ({gz} : Set Gmat)) = 5 ^ 7 * 1209600)
    (hCw : Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw wcW} : Set Gmat)) = 6048000)
    (hvp : IsConj (gw Id.c5_vp) xGmat)
    {y h : ↥(cent tGmat)} {c : ℕ} (hc : 1 ≤ c) (hcomm : Commute y h) (hyo : orderOf y = 5)
    (hho : orderOf h = 2 ^ c) (hyB : π5 y ∈ Subgroup.zpowers zFive) :
    ∃ (e : Gmat) (j k : ℕ), ¬ 5 ∣ j ∧ 1 ≤ k ∧ k < 13 ∧
      e * ((y : Gmat) * (h : Gmat)) * e⁻¹ = gz ^ j * repGm k ∧
      e * tGmat * e⁻¹ = gw Id.c5_vpp := by
  have hyo' : orderOf (y : Gmat) = 5 := by rw [Subgroup.orderOf_coe]; exact hyo
  have hho' : orderOf (h : Gmat) = 2 ^ c := by rw [Subgroup.orderOf_coe]; exact hho
  obtain ⟨m, j, hj, hmy⟩ := hFL (y : Gmat) y.2 hyo' (by simpa using hyB)
  -- `t' = m tGmat m⁻¹` commutes with `gz`
  have ht_y : (y : Gmat) * tGmat = tGmat * (y : Gmat) := by
    have := Subgroup.mem_centralizer_iff.1 y.2 tGmat (Set.mem_singleton _)
    exact this.symm
  have ht_h : (h : Gmat) * tGmat = tGmat * (h : Gmat) := by
    have := Subgroup.mem_centralizer_iff.1 h.2 tGmat (Set.mem_singleton _)
    exact this.symm
  have hgzt : gz ^ j * (m * tGmat * m⁻¹) = (m * tGmat * m⁻¹) * gz ^ j := by
    rw [← hmy]
    calc m * (y : Gmat) * m⁻¹ * (m * tGmat * m⁻¹) = m * ((y : Gmat) * tGmat) * m⁻¹ := by group
      _ = m * (tGmat * (y : Gmat)) * m⁻¹ := by rw [ht_y]
      _ = m * tGmat * m⁻¹ * (m * (y : Gmat) * m⁻¹) := by group
  have hgzt' := gz_comm_of_pow hj hgzt
  have htc : (m * tGmat * m⁻¹) ∈ Subgroup.centralizer ({gz} : Set Gmat) :=
    Subgroup.mem_centralizer_iff.2 (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hgzt')
  have hto : orderOf (m * tGmat * m⁻¹) = 2 := by
    have := MulEquiv.orderOf_eq (MulAut.conj m) tGmat
    simp only [MulAut.conj_apply] at this
    rw [this]; exact orderOf_tGmat
  have hct : IsConj (m * tGmat * m⁻¹) tGmat := isConj_iff.2 ⟨m⁻¹, by group⟩
  obtain ⟨c0, hc0, hcv⟩ := twoA_invol_conj_vpp hcardz hCw hvp _ htc hto hct
  have hc0z : gz * c0 = c0 * gz := Subgroup.mem_centralizer_iff.1 hc0 gz (Set.mem_singleton _) |>.symm.symm
  set n : Gmat := c0 * m with hn
  have hnt : n * tGmat * n⁻¹ = gw Id.c5_vpp := by
    rw [← hcv, hn]; group
  have hny : n * (y : Gmat) * n⁻¹ = gz ^ j := by
    rw [hn, show c0 * m * (y : Gmat) * (c0 * m)⁻¹ = c0 * (m * (y : Gmat) * m⁻¹) * c0⁻¹ by group, hmy]
    have : Commute c0 (gz ^ j) := (Commute.pow_right (show Commute c0 gz from hc0z.symm) j)
    rw [this.eq]; group
  -- `h' = n h n⁻¹`
  set h' : Gmat := n * (h : Gmat) * n⁻¹ with hh'
  have hh'z : gz * h' = h' * gz := by
    apply gz_comm_of_pow hj
    rw [← hny, hh']
    have hyh : (y : Gmat) * (h : Gmat) = (h : Gmat) * (y : Gmat) := congrArg Subtype.val hcomm.eq
    calc n * (y : Gmat) * n⁻¹ * (n * (h : Gmat) * n⁻¹) = n * ((y : Gmat) * (h : Gmat)) * n⁻¹ := by group
      _ = n * ((h : Gmat) * (y : Gmat)) * n⁻¹ := by rw [hyh]
      _ = n * (h : Gmat) * n⁻¹ * (n * (y : Gmat) * n⁻¹) := by group
  have hh'v : h' * gw Id.c5_vpp = gw Id.c5_vpp * h' := by
    rw [← hnt, hh']
    calc n * (h : Gmat) * n⁻¹ * (n * tGmat * n⁻¹) = n * ((h : Gmat) * tGmat) * n⁻¹ := by group
      _ = n * (tGmat * (h : Gmat)) * n⁻¹ := by rw [ht_h]
      _ = n * tGmat * n⁻¹ * (n * (h : Gmat) * n⁻¹) := by group
  have hh'o : orderOf h' = 2 ^ c := by
    have := MulEquiv.orderOf_eq (MulAut.conj n) (h : Gmat)
    simp only [MulAut.conj_apply] at this
    rw [hh', this]; exact hho'
  obtain ⟨x, hxz, hxv, k, hk, hxk⟩ := cover_Gmat (le_of_eq hCw)
    (by show Nat.card (Subgroup.centralizer ({gz} : Set Gmat)) ∣ _; rw [hcardz]) hh'z hh'v hh'o
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have hrep : repGm 0 = 1 := by
      simp [repGm, repEl, wordElt, repW]
    rw [hk0', hrep] at hxk
    have : h' = 1 := by
      calc h' = x⁻¹ * (x * h' * x⁻¹) * x := by group
        _ = 1 := by rw [hxk]; group
    have : (h : Gmat) = 1 := by
      calc (h : Gmat) = n⁻¹ * (n * (h : Gmat) * n⁻¹) * n := by group
        _ = 1 := by rw [← hh', this]; group
    rw [this, orderOf_one] at hho'
    have h21 : 2 ^ c = 1 := hho'.symm
    have h22 : 2 ≤ 2 ^ c := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc
    omega
  refine ⟨x * n, j, k, hj, hk1, hk, ?_, ?_⟩
  · have e1 : (x * n) * ((y : Gmat) * (h : Gmat)) * (x * n)⁻¹ =
        x * (n * (y : Gmat) * n⁻¹) * x⁻¹ * (x * (n * (h : Gmat) * n⁻¹) * x⁻¹) := by group
    rw [e1, hny, ← hh', hxk]
    have : Commute x (gz ^ j) := Commute.pow_right (show Commute x gz from hxz.symm) j
    rw [this.eq]; group
  · have : (x * n) * tGmat * (x * n)⁻¹ = x * (n * tGmat * n⁻¹) * x⁻¹ := by group
    rw [this, hnt]
    exact by
      have := hxv
      calc x * gw Id.c5_vpp * x⁻¹ = gw Id.c5_vpp * x * x⁻¹ := by rw [this]
        _ = gw Id.c5_vpp := by group

/-- **Core of `H_B5B`**: every `g ∈ C_B(zFive)` with `zFive ∈ ⟨g⟩` and `orderOf g = 2^a · 5` (`a ≥ 1`) is a commutator in `B`. -/
theorem hodd5B_core (hCw : Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw wcW} : Set Gmat)) = 6048000)
    (hcardz : Nat.card (Subgroup.centralizer ({gz} : Set Gmat)) = 5 ^ 7 * 1209600)
    (hvp : IsConj (gw Id.c5_vp) xGmat) (hFL : FiveLift) (hW : Witness) :
    ∀ g ∈ Subgroup.centralizer ({zFive} : Set NativeSporadic.B), zFive ∈ Subgroup.zpowers g →
      ∀ a, 1 ≤ a → orderOf g = 2 ^ a * 5 → g ∈ commutatorSet NativeSporadic.B := by
  intro g _ hzg a ha hog
  obtain ⟨gt, y, h, c, hgt, hc, hgyh, hcomm, hyo, hho, hyB⟩ := lift_split ha hog hzg
  obtain ⟨e, j, k, hj, hk1, hk13, hE, hEt⟩ :=
    conj_to_vpp hFL hcardz hCw hvp hc hcomm hyo hho hyB
  have hj1 : 1 ≤ j % 5 := by
    rcases Nat.eq_zero_or_pos (j % 5) with h0 | h0
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hj
    · exact h0
  have hjlt : j % 5 < 5 := Nat.mod_lt _ (by norm_num)
  obtain ⟨α, β, hα, hβ, hαβ⟩ := hW k hk1 hk13 (j % 5) hj1 hjlt
  rw [← pow_eq_pow_mod j gz_pow5] at hαβ
  -- conjugate back
  have hgtG : (gt : Gmat) = (y : Gmat) * (h : Gmat) := by rw [hgyh]; rfl
  have hback : e⁻¹ * (gz ^ j * repGm k) * e = (gt : Gmat) := by
    rw [hgtG, ← hE]; group
  have hbackt : e⁻¹ * gw Id.c5_vpp * e = tGmat := by
    rw [← hEt]; group
  have hcent : ∀ x : Gmat, x * gw Id.c5_vpp = gw Id.c5_vpp * x → e⁻¹ * x * e ∈ cent tGmat := by
    intro x hx
    refine Subgroup.mem_centralizer_iff.2 (fun w hw => ?_)
    rw [Set.mem_singleton_iff.1 hw, ← hbackt]
    calc e⁻¹ * gw Id.c5_vpp * e * (e⁻¹ * x * e) = e⁻¹ * (gw Id.c5_vpp * x) * e := by group
      _ = e⁻¹ * (x * gw Id.c5_vpp) * e := by rw [hx]
      _ = e⁻¹ * x * e * (e⁻¹ * gw Id.c5_vpp * e) := by group
  let A' : ↥(cent tGmat) := ⟨e⁻¹ * α * e, hcent α hα⟩
  let B' : ↥(cent tGmat) := ⟨e⁻¹ * β * e, hcent β hβ⟩
  have hcomm_conj : ⁅A', B'⁆ = gt ∨ ⁅A', B'⁆ = gt * tC := by
    rcases hαβ with h1 | h1
    · left
      apply Subtype.ext
      have : (⁅A', B'⁆ : ↥(cent tGmat)).1 = e⁻¹ * ⁅α, β⁆ * e := by
        simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, A', B']; group
      rw [this, h1, hback]
    · right
      apply Subtype.ext
      have : (⁅A', B'⁆ : ↥(cent tGmat)).1 = e⁻¹ * ⁅α, β⁆ * e := by
        simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, A', B']; group
      rw [this, h1]
      show _ = (gt : Gmat) * tGmat
      rw [← hback, ← hbackt]; group
  have hπt : π5 tC = 1 := by
    have : tC ∈ π5.ker := by rw [π5_ker]; exact Subgroup.mem_zpowers tC
    exact this
  have hg : g = ⁅π5 A', π5 B'⁆ := by
    rw [← map_commutatorElement]
    rcases hcomm_conj with h1 | h1
    · rw [h1, hgt]
    · rw [h1, map_mul, hπt, mul_one, hgt]
  exact mem_commutatorSet_iff.2 ⟨π5 A', π5 B', hg.symm⟩

end CFSG.LeanEval.Ore.M.C5B.B5B
