module

public import LeanEval.Ore.Sporadic.M3B.FixIn2
public import LeanEval.Ore.Sporadic.M3B.ConjW
public import LeanEval.Ore.Sporadic.M3B.StepTM

/-!
# M3B P14: `FixUniqueIn H0 C zH0` and `FixUniqueIn H0 C wH0`

Leaves (hypotheses): `hB : Bridge`, `hker : ker ρ = Q` (P11), `hcard : |ρ(H0)| = 2|Suz|`, the class data
`hcls`, `hcls8` of the involutions of `ρ(H0)` (P9), `h2A : |C(uH0)| = 2|B|` (2A-ness of `uH0`), and, for `w`,
`hCw : 6635520 ≤ |C_R(ρ wH0)|`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned CFSG.Monster.Existence CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterElevenLocal

theorem rho_zH_neg (hB : Bridge) : rhoH0 ⟨zH0, zH0_mem hB⟩ = -1 := by
  apply Units.ext
  have h := actMat_zH0 hB
  rw [Units.val_neg, Units.val_one, ← h]
  exact coe_rhoL ⟨zH0, (zH0_mem hB).1⟩

theorem zH_sq (hB : Bridge) : (⟨zH0, zH0_mem hB⟩ : H0) * ⟨zH0, zH0_mem hB⟩ = 1 :=
  Subtype.ext zH0_sq

theorem wH_sq (hB : Bridge) : (⟨wH0, wH0_mem hB⟩ : H0) * ⟨wH0, wH0_mem hB⟩ = 1 :=
  Subtype.ext wH0_sq

theorem uH_sq (hB : Bridge) : (⟨uH0, uH0_mem hB⟩ : H0) * ⟨uH0, uH0_mem hB⟩ = 1 :=
  Subtype.ext (by rw [← pow_two]; exact uH0_sq)

/-- an involution of `H0` has an involution as `ρ`-image -/
theorem orderOf_rho_two (hker : rhoH0.ker = QQ.subgroupOf H0) {y : H0} (hy : y * y = 1)
    (hy1 : y ≠ 1) : orderOf (rhoH0 y) = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · rw [← map_pow, pow_two, hy, map_one]
  · intro h1
    have hmem : y ∈ rhoH0.ker := h1
    rw [hker] at hmem
    have h3 : orderOf (y : Gmat) ∣ 3 ^ 13 := orderOf_dvd_of_QQ (Subgroup.mem_subgroupOf.mp hmem)
    rw [Subgroup.orderOf_coe] at h3
    have h2 : orderOf y = 2 := orderOf_eq_prime (by rw [pow_two]; exact hy) hy1
    rw [h2] at h3
    have : (2 : ℕ) ∣ 3 ^ 13 := h3
    omega

/-- lower bound for `|C_{H0}(zH0)|` -/
theorem card_cent_zH0_ge (hB : Bridge) (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hcard : Nat.card rhoH0.range = 2 * 448345497600) :
    6 * 448345497600 ≤ Nat.card ↥(Subgroup.centralizer ({zH0} : Set Gmat) ⊓ (H0 : Subgroup Gmat)) := by
  have h3 : Nat.card (Subgroup.zpowers tbw) = 3 := by
    rw [Nat.card_zpowers, tbCommData.orderOf_z]
  have hT2 : Subgroup.zpowers tbw ≤ Subgroup.centralizer ({zH0} : Set Gmat) := by
    rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    exact zH0_comm hB
  have := card_cent_H0_ge hker (zH_sq hB) (Subgroup.zpowers tbw)
    (Subgroup.zpowers_le.2 tbw_mem) hT2
  have hcen : Subgroup.centralizer ({rhoH0 ⟨zH0, zH0_mem hB⟩} : Set (GL (Fin 12) (ZMod 3))) ⊓
      rhoH0.range = rhoH0.range := by
    rw [rho_zH_neg hB]
    ext g
    simp only [Subgroup.mem_inf, and_iff_right_iff_imp]
    intro _
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    apply Units.ext
    simp
  rw [hcen, h3, hcard] at this
  linarith

theorem H0_sub_C : (H0 : Subgroup Gmat) ≤ Subgroup.centralizer ({tbw} : Set Gmat) := inf_le_right

theorem card_cent_conj_ge (C : Subgroup Gmat) (z y a : Gmat) (ha : a ∈ C) (h : a⁻¹ * z * a = y) :
    Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓ C) ≤
      Nat.card ↥(Subgroup.centralizer ({y} : Set Gmat) ⊓ C) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have := card_conj_le C y a⁻¹ (C.inv_mem ha)
  rw [inv_inv] at this
  have e : a * y * a⁻¹ = z := by rw [← h]; group
  rwa [e] at this

theorem card_cent_conj_leC (C : Subgroup Gmat) (x y a : Gmat) (ha : a ∈ C) (h : a⁻¹ * x * a = y) :
    Nat.card ↥(Subgroup.centralizer ({y} : Set Gmat) ⊓ C) ≤
      Nat.card ↥(Subgroup.centralizer ({x} : Set Gmat) ⊓ C) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  rw [← h]; exact card_conj_le C x a ha

theorem monsterBaby_ne_twoB : 2 * monsterBabyOrder ≠ twoBCentralizerOrder := by
  norm_num [monsterBabyOrder, twoBCentralizerOrder]

/-- an element `H0`-conjugate to `uH0` has centralizer of order `2|B|`; an element conjugate to `xGmat` does not -/
theorem not_u_and_x (u y x g c : Gmat) (h2A : Nat.card (Subgroup.centralizer ({u} : Set Gmat)) =
      2 * monsterBabyOrder)
    (hyu : y = c * u * c⁻¹) (hyx : y = g * x * g⁻¹) (hx : Nat.card (Subgroup.centralizer ({x} : Set Gmat)) =
      twoBCentralizerOrder) : False := by
  have h1 : Nat.card (Subgroup.centralizer ({y} : Set Gmat)) = 2 * monsterBabyOrder := by
    rw [hyu, card_centralizer_conj_eq, h2A]
  have h2 : Nat.card (Subgroup.centralizer ({y} : Set Gmat)) = twoBCentralizerOrder := by
    rw [hyx, card_centralizer_conj_eq, hx]
  exact monsterBaby_ne_twoB (h1.symm.trans h2)

theorem zH0_eq_conj : zH0 = hzH0⁻¹ * xGmat * hzH0 := by
  calc zH0 = hzH0⁻¹ * (hzH0 * zH0) := by group
    _ = hzH0⁻¹ * (xGmat * hzH0) := by rw [zH0_conj]
    _ = _ := by group

theorem wH0_eq_conj : wH0 = (gw hwN)⁻¹ * xGmat * gw hwN := by
  calc wH0 = (gw hwN)⁻¹ * (gw hwN * wH0) := by group
    _ = (gw hwN)⁻¹ * (xGmat * gw hwN) := by rw [wH0_conj]
    _ = _ := by group

/-- the common setting of the two fusion arguments: classification of the `ρ`-image of an involution -/
structure Cls (hB : Bridge) : Prop where
  hker : rhoH0.ker = QQ.subgroupOf H0
  hcard : Nat.card rhoH0.range = 2 * 448345497600
  hcls : ∀ A ∈ rhoH0.range, orderOf A = 2 →
    (mfix A = 0 ∧ A = -1) ∨
      (mfix A = 4 ∧ ∃ h ∈ rhoH0.range, A = h * rhoH0 ⟨wH0, wH0_mem hB⟩ * h⁻¹) ∨ mfix A = 8
  hcls8 : ∀ A ∈ rhoH0.range, orderOf A = 2 → mfix A = 8 →
    ∃ h ∈ rhoH0.range, A = h * rhoH0 ⟨uH0, uH0_mem hB⟩ * h⁻¹
  h2A : Nat.card (Subgroup.centralizer ({uH0} : Set Gmat)) = 2 * monsterBabyOrder

/-- an involution `y ∈ H0` whose `ρ`-image is a conjugate of `ρ x` is `H0`-conjugate to `x` -/
theorem H0_conj_of_rho (hker : rhoH0.ker = QQ.subgroupOf H0) {x y : H0} (hx : x * x = 1)
    (hy : y * y = 1) (h : H0) (hh : rhoH0 y = rhoH0 h * rhoH0 x * (rhoH0 h)⁻¹) :
    ∃ d : H0, y = d⁻¹ * x * d := by
  have hx' : (h * x * h⁻¹) * (h * x * h⁻¹) = 1 := by
    calc (h * x * h⁻¹) * (h * x * h⁻¹) = h * (x * x) * h⁻¹ := by group
      _ = 1 := by rw [hx]; group
  have hρ : rhoH0 y = rhoH0 (h * x * h⁻¹) := by rw [hh, map_mul, map_mul, map_inv]
  obtain ⟨c, -, e⟩ := fuse hker hx' hy hρ
  refine ⟨(c * h)⁻¹, ?_⟩
  have : y = c * (h * x * h⁻¹) * c⁻¹ := by rw [← e]; group
  rw [this]; group

theorem hFz_of (hB : Bridge) (I : Cls hB) :
    FixUniqueIn H0 (Subgroup.centralizer {tbw}) zH0 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  set C : Subgroup Gmat := Subgroup.centralizer ({tbw} : Set Gmat) with hC
  have hlow := card_cent_zH0_ge hB I.hker I.hcard
  have hup := card_centralizer_zH0_le hB
  have hle : Subgroup.centralizer ({zH0} : Set Gmat) ⊓ (H0 : Subgroup Gmat) ≤
      Subgroup.centralizer ({zH0} : Set Gmat) ⊓ C := inf_le_inf_left _ H0_sub_C
  have heq : Subgroup.centralizer ({zH0} : Set Gmat) ⊓ (H0 : Subgroup Gmat) =
      Subgroup.centralizer ({zH0} : Set Gmat) ⊓ C :=
    Subgroup.eq_of_le_of_card_ge hle (hup.trans hlow)
  have hcent : Subgroup.centralizer ({zH0} : Set Gmat) ⊓ C ≤ H0 := by
    intro g hg
    rw [← heq] at hg
    exact (Subgroup.mem_inf.1 hg).2
  have hlowC : 6 * 448345497600 ≤ Nat.card ↥(Subgroup.centralizer ({zH0} : Set Gmat) ⊓ C) := by
    rw [← heq]; exact hlow
  refine fixUniqueIn_of_centralizer H0_sub_C hcent ?_
  intro a ha hy
  set y : Gmat := a⁻¹ * zH0 * a with hyd
  let yH : H0 := ⟨y, hy⟩
  let zH : H0 := ⟨zH0, zH0_mem hB⟩
  have hyy : yH * yH = 1 := by
    apply Subtype.ext
    show y * y = 1
    calc y * y = a⁻¹ * (zH0 * zH0) * a := by rw [hyd]; group
      _ = 1 := by rw [zH0_sq]; group
  have hy1 : yH ≠ 1 := by
    intro h1
    have : y = 1 := congrArg Subtype.val h1
    have : zH0 = 1 := by
      have e : zH0 = a * y * a⁻¹ := by rw [hyd]; group
      rw [e, this]; group
    have h2 := rho_zH_neg hB
    have hz1 : (⟨zH0, zH0_mem hB⟩ : H0) = 1 := Subtype.ext this
    rw [hz1, map_one] at h2
    exact neg_one_ne_one_GL h2.symm
  have hρ2 := orderOf_rho_two I.hker hyy hy1
  have hmem : rhoH0 yH ∈ rhoH0.range := ⟨yH, rfl⟩
  have hcardy : 6 * 448345497600 ≤ Nat.card ↥(Subgroup.centralizer ({y} : Set Gmat) ⊓ C) :=
    hlowC.trans (card_cent_conj_ge C zH0 y a ha rfl)
  rcases I.hcls (rhoH0 yH) hmem hρ2 with ⟨-, hA⟩ | ⟨-, ⟨h, hh, hA⟩⟩ | h8
  · -- same class as `zH0`
    obtain ⟨c, -, e⟩ := fuse I.hker (zH_sq hB) hyy (by rw [hA, rho_zH_neg hB])
    refine ⟨(c⁻¹ : H0), (c⁻¹).2, ?_⟩
    have : y = (c : Gmat) * zH0 * (c : Gmat)⁻¹ := by
      have := congrArg Subtype.val e
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
      rw [← this]; group
      rfl
    rw [this]; simp
  · -- w-type: card contradiction
    exfalso
    obtain ⟨h₀, rfl⟩ := hh
    obtain ⟨d, hd⟩ := H0_conj_of_rho I.hker (wH_sq hB) hyy h₀ hA
    have hdC : (d : Gmat) ∈ C := H0_sub_C d.2
    have hy' : (d : Gmat)⁻¹ * wH0 * (d : Gmat) = y := by
      have := congrArg Subtype.val hd
      simpa using this.symm
    have := card_cent_conj_leC C wH0 y d hdC hy'
    have hw := card_centralizer_wH0_le hB
    have hw' : Nat.card ↥(Subgroup.centralizer ({wH0} : Set Gmat) ⊓ C) ≤ 2 ^ 14 * 3 ^ 9 * 5 := hw
    omega
  · -- u-type: 2A versus 2B
    exfalso
    obtain ⟨h₀, hh₀, hA⟩ := I.hcls8 _ hmem hρ2 h8
    obtain ⟨h₁, rfl⟩ := hh₀
    obtain ⟨d, hd⟩ := H0_conj_of_rho I.hker (uH_sq hB) hyy h₁ hA
    have hyu : y = (d : Gmat)⁻¹ * uH0 * (d : Gmat) := by
      have := congrArg Subtype.val hd
      simpa using this
    have hyx : y = (a⁻¹ * hzH0⁻¹) * xGmat * (a⁻¹ * hzH0⁻¹)⁻¹ := by
      rw [hyd, zH0_eq_conj]; group
    refine not_u_and_x uH0 y xGmat (a⁻¹ * hzH0⁻¹) (d : Gmat)⁻¹ I.h2A ?_ hyx natCard_cent_xGmat
    rw [hyu]; simp

end CFSG.LeanEval.Ore.M3B

