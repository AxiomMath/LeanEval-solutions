module

public import LeanEval.Ore.Sporadic.MLoc.CgenSplit
public import LeanEval.Ore.Sporadic.MLoc.Exist
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMSevenShape
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMSevenHe
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMSevenHeE8
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMSevenZTwoA
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus

/-!
# `CgL7`: no candidate of `H_Cgen′` has order divisible by 7

Every order-7 element of `C(tGmat)` is `M`-conjugate to `t7A = dG`: a 2A involution commutes with
`dG`, all 2A involutions are conjugate, so a conjugate `d` of `dG` lies in `C(tGmat)`; then
`exists_conj_pow_of_twoA` gives `y ~ d^m`, and `rat_dG` (`dG ~ dG^3`) removes the exponent.
-/

@[expose] public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open
open CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMSeven

theorem card_centralizer_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (x : G) :
    Nat.card (Subgroup.centralizer ({e x} : Set H)) =
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  refine Nat.card_congr (Equiv.subtypeEquiv e.symm.toEquiv (fun h => ?_))
  simp only [Subgroup.mem_centralizer_singleton_iff, MulEquiv.coe_toEquiv]
  constructor
  · intro hh
    have := congrArg e.symm hh
    simpa [map_mul] using this
  · intro hh
    have := congrArg e hh
    simpa [map_mul] using this

theorem isConj_pow_of_three {G : Type*} [Group G] (x c : G) (hx : x ^ 7 = 1)
    (hc : c * x * c⁻¹ = x ^ 3) (m : ℕ) (hm : ¬ 7 ∣ m) : IsConj x (x ^ m) := by
  have key : ∀ k : ℕ, (c ^ k) * x * (c ^ k)⁻¹ = x ^ (3 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc c ^ (k + 1) * x * (c ^ (k + 1))⁻¹ = c * ((c ^ k) * x * (c ^ k)⁻¹) * c⁻¹ := by
            rw [pow_succ', mul_inv_rev]; group
        _ = c * x ^ (3 ^ k) * c⁻¹ := by rw [ih]
        _ = (c * x * c⁻¹) ^ (3 ^ k) := by rw [conj_pow]
        _ = x ^ (3 ^ (k + 1)) := by rw [hc, ← pow_mul, pow_succ']
  have hmod : ∃ k : ℕ, 3 ^ k % 7 = m % 7 := by
    have : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
    rcases this with h | h | h | h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨2, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨4, by simp [h]⟩
    · exact ⟨5, by simp [h]⟩
    · exact ⟨3, by simp [h]⟩
  obtain ⟨k, hk⟩ := hmod
  have : x ^ m = x ^ (3 ^ k) := by
    rw [← Nat.mod_add_div m 7, ← Nat.mod_add_div (3 ^ k) 7, hk, pow_add, pow_add, pow_mul,
      pow_mul, hx, one_pow, one_pow]
  rw [this, ← key k]
  exact isConj_iff.mpr ⟨c ^ k, rfl⟩

open CFSG.AGLEmbedding.Norton.MON5_7 (dG)
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus (rat_dG)

theorem seven_conj_dG (y : Gmat) (hy : orderOf y = 7) (hty : tGmat * y = y * tGmat) :
    IsConj dG y := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hE : MonsterExistenceStatement MGriess :=
    CFSG.Milestones.cl_lit_monster_existence_griess_conway
  obtain ⟨hcls, h2A, h2B, hG5⟩ := gmat_seven_bounds
  obtain ⟨hHk, ⟨e⟩⟩ := tabMSeven_he_le_cent_dG
  obtain ⟨-, ⟨t', ht'o, ht'd, ht'c⟩, -, -⟩ :=
    tabMSeven_sevenA_facts hePE8 hcls h2A h2B hG5 CFSG.HardMathSupport.Timmesfeld.SporadicBalance.orderOf_dG hHk e
  have hcard : ∀ x : MGriess, Nat.card (Subgroup.centralizer ({x} : Set MGriess)) =
      Nat.card (Subgroup.centralizer ({eG x} : Set Gmat)) := fun x =>
    (card_centralizer_equiv eG x).symm
  have hmap : ∀ x : MGriess, Nat.card (Subgroup.centralizer ({x} : Set MGriess)) =
      Nat.card (Subgroup.centralizer ({eG x} : Set Gmat)) := hcard
  set t0 : MGriess := eG.symm tGmat with ht0def
  set t0' : MGriess := eG.symm t' with ht0'def
  have ht0o : orderOf t0 = 2 := by rw [ht0def, MulEquiv.orderOf_eq, CFSG.Monster.Tri.orderOf_tGmat]
  have ht0'o : orderOf t0' = 2 := by rw [ht0'def, MulEquiv.orderOf_eq, ht'o]
  have htc0 : Nat.card (Subgroup.centralizer ({t0} : Set MGriess)) = 2 * monsterBabyOrder := by
    rw [hmap, ht0def, MulEquiv.apply_symm_apply]
    exact CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat.natCard_centralizer_tGmat
  have htc0' : Nat.card (Subgroup.centralizer ({t0'} : Set MGriess)) = 2 * monsterBabyOrder := by
    rw [hmap, ht0'def, MulEquiv.apply_symm_apply]
    exact ht'c
  obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_of_card_twoA hE ht0'o ht0o htc0' htc0)
  set d0 : MGriess := eG.symm dG with hd0def
  set d : MGriess := c * d0 * c⁻¹ with hddef
  have hd : orderOf d = 7 := by
    have h1 : orderOf (c * d0 * c⁻¹) = orderOf d0 := by
      have := MulEquiv.orderOf_eq (MulAut.conj c) d0
      simpa [MulAut.conj_apply] using this
    rw [hddef, h1, hd0def, MulEquiv.orderOf_eq,
      CFSG.HardMathSupport.Timmesfeld.SporadicBalance.orderOf_dG]
  have htd0 : t0' * d0 = d0 * t0' := by
    apply eG.injective
    simp only [map_mul, ht0'def, hd0def, MulEquiv.apply_symm_apply]
    exact ht'd
  have htd : t0 * d = d * t0 := by
    rw [← hc, hddef]
    calc c * t0' * c⁻¹ * (c * d0 * c⁻¹) = c * (t0' * d0) * c⁻¹ := by group
      _ = c * (d0 * t0') * c⁻¹ := by rw [htd0]
      _ = c * d0 * c⁻¹ * (c * t0' * c⁻¹) := by group
  set y0 : MGriess := eG.symm y with hy0def
  have hy0 : orderOf y0 = 7 := by rw [hy0def, MulEquiv.orderOf_eq, hy]
  have hty0 : t0 * y0 = y0 * t0 := by
    apply eG.injective
    simp only [map_mul, ht0def, hy0def, MulEquiv.apply_symm_apply]
    exact hty
  obtain ⟨g, m, hg⟩ := exists_conj_pow_of_twoA hE ht0o htc0 hd htd hy0 hty0
  have hgm : eG g * y * (eG g)⁻¹ = (eG c * dG * (eG c)⁻¹) ^ m := by
    have := congrArg eG hg
    simpa [map_mul, map_pow, map_inv, hy0def, hddef, hd0def] using this
  have hyconj : IsConj y (dG ^ m) := by
    rw [conj_pow] at hgm
    refine isConj_iff.mpr ⟨(eG c)⁻¹ * eG g, ?_⟩
    calc (eG c)⁻¹ * eG g * y * ((eG c)⁻¹ * eG g)⁻¹
        = (eG c)⁻¹ * (eG g * y * (eG g)⁻¹) * eG c := by group
      _ = dG ^ m := by rw [hgm]; group
  have hm7 : ¬ 7 ∣ m := by
    intro h
    obtain ⟨k, rfl⟩ := h
    have : dG ^ (7 * k) = 1 := by
      rw [pow_mul, CFSG.AGLEmbedding.Norton.MON5_7.dG_pow, one_pow]
    have hy1 : y = 1 := by
      exact isConj_one_left.1 (this ▸ hyconj : IsConj y 1)
    rw [hy1, orderOf_one] at hy; omega
  obtain ⟨c3, hc3⟩ := rat_dG
  exact (isConj_pow_of_three dG c3 CFSG.AGLEmbedding.Norton.MON5_7.dG_pow hc3 m hm7).trans
    hyconj.symm

theorem cgL7 : CgL7 := by
  intro g hC h7
  obtain ⟨hgC, -, hgr, -⟩ := hC
  obtain ⟨hmem, hord, hne⟩ := root_spec (by norm_num : Nat.Prime 7) h7
  have hyC : g ^ (orderOf g / 7) ∈ Subgroup.centralizer ({tGmat} : Set Gmat) := pow_mem hgC _
  have hcomm : tGmat * g ^ (orderOf g / 7) = g ^ (orderOf g / 7) * tGmat :=
    (Subgroup.mem_centralizer_iff.mp hyC) tGmat rfl
  exact hgr ⟨g ^ (orderOf g / 7), hmem, hne,
    Or.inr (Or.inr (Or.inr (Or.inl (seven_conj_dG _ hord hcomm))))⟩

end CFSG.LeanEval.Ore.M
