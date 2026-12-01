module

public import LeanEval.Ore.Sporadic.MLoc.Good3A.Frame
public import LeanEval.Ore.Sporadic.Fi24D.Main
public import LeanEval.Ore.Sporadic.Fi24D.ClassId
public import LeanEval.Ore.Sporadic.MHmat.PreM
public import LeanEval.Ore.Sporadic.Fi24D.EvalGrp
public import LeanEval.Ore.Sporadic.Fi24.FixCount
public import LeanEval.Ore.Sporadic.MLoc.J3A.Main4
public import LeanEval.Ore.Sporadic.MLoc.YLink
public import LeanEval.Ore.Sporadic.MLoc.Good3A.TwoB.Main
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSeven

/-!
# Good3A: the lift of the `2b` involution of `Fi24'` is `M`-2B (leaf, `BLUEPRINT-Good3A.md`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA
  CFSG.LeanEval.Ore.Fi24D CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.KC.Fi24FixP CFSG.KC.Fi24NetPt
  CFSG.YGroups.Y443 CFSG.LeanEval.Ore.MWord CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three CFSG.YGroups.Y443Native CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance


/-- An element `wordElt w` of order dividing 2 with `504` fixed points is conjugate to `rep 2`. -/
theorem isConj_rep2_of_chain2 (w : List ℕ) (hw : ∀ l ∈ w, l < 26)
    (h2 : wordElt (w ++ w) = wordElt [])
    (hfix : fixOK (planeL CFSG.KD.Fi24Net.NW) w 504 = true) :
    IsConj (Fi24D.rep 2) (wordElt w) := by
  have hpow : wordElt w ^ 2 = 1 := by
    rw [wordElt_append, wordElt_nil] at h2
    rw [pow_two]; exact h2
  have hf := CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound hw hfix
  have hne : wordElt w ≠ 1 := by
    intro h1
    rw [h1] at hf
    simp only [one_smul, Subtype.coe_prop, Nat.card_eq_fintype_card, Fintype.card_subtype_compl] at hf
    simp at hf
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact Fi24D.isConj_rep2_of_fix _ (orderOf_eq_prime hpow hne) hf

section Base

set_option maxRecDepth 100000

open CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Good3A.TwoB

theorem yw_even_tb : yw.length % 2 = 0 := by decide

theorem yw_lt_tb : ∀ c ∈ yw, c < 11 := by decide

set_option maxHeartbeats 800000 in
theorem conj_tb : IsConj (Fi24D.rep 2) (yJ (yWordC yw yw_even_tb yw_lt_tb)) := by
  rw [J3A.yJ_chain]
  refine isConj_rep2_of_chain2 _ (by decide +kernel)
    (Fi24D.eq_of_ev (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by quickRfl)

theorem base_tb : ∃ c : Gmat, c * eG (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
    (yWordC yw yw_even_tb yw_lt_tb) ^ 3) * c⁻¹ = xGmat := by
  have h : wordLin l0 = wordLin r0 := eqW
  have h' : gw l0 = gw r0 := Subtype.ext h
  have hP : PairsOK (List.replicate 3 yp).flatten := by decide
  have hE : eG (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
      (yWordC yw yw_even_tb yw_lt_tb) ^ 3) = gw (pairsWord (List.replicate 3 yp).flatten) := by
    rw [map_pow, eG_yMc_yWordC, ← map_pow, ← mElt_flatten_replicate]
    exact Subtype.ext (coe_fM_mElt hP)
  have hx : gw [Native.Gen.rho (true, 0, 0)] = xGmat := tG_eq_xGmat
  refine ⟨(gw cw)⁻¹, ?_⟩
  rw [hE]
  simp only [l0, r0, gw_append, hx] at h'
  rw [inv_inv, mul_assoc, h']; group


/-- Cubes of two Y442 lifts of `J`-conjugate elements are conjugate in `MGriess`. -/
theorem yMc_cube_conj (hG : Gmat = AutO) (y yc : ↥(commutator (YGroup 4 4 2)))
    (hconj : IsConj (yJ y) (yJ yc)) :
    ∃ u : MGriess, yMc hG y ^ 3 = u * yMc hG yc ^ 3 * u⁻¹ := by
  have hc := centralizer_zetaM_eq_range tabBThreeACard_thm hG
  have h := ker_yMc_le hG
  obtain ⟨hζ3, -, hzr, hker⟩ := ker_coverHom_yMc hG h
  have hcentr : ∀ d : ↥(yMc hG).range, (d : MGriess) * zetaM hG = zetaM hG * (d : MGriess) := by
    intro d
    have : (d : MGriess) ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess) := by
      rw [hc]; exact d.2
    exact Subgroup.mem_centralizer_singleton_iff.1 this
  have hz3 : zetaM hG ^ 3 = 1 := by rw [← hζ3]; exact pow_orderOf_eq_one _
  set ζ' : ↥(yMc hG).range := ⟨zetaM hG, hzr⟩ with hζ'
  have hζc : ∀ d : ↥(yMc hG).range, d * ζ' = ζ' * d := fun d => Subtype.ext (hcentr d)
  have hζ'3 : ζ' ^ 3 = 1 := Subtype.ext hz3
  obtain ⟨c, hc'⟩ := isConj_iff.1 hconj
  obtain ⟨u, hu⟩ := coverHom_surjective h yJ_surjective c
  set a : ↥(yMc hG).range := (yMc hG).rangeRestrict y with ha
  set b : ↥(yMc hG).range := (yMc hG).rangeRestrict yc with hb
  have hca : coverHom (yMc hG) yJ h a = yJ y := by
    rw [ha, coverHom_rangeRestrict]
  have hcb : coverHom (yMc hG) yJ h b = yJ yc := by
    rw [hb, coverHom_rangeRestrict]
  have h1 : coverHom (yMc hG) yJ h (u * a * u⁻¹ * b⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hu, hca, hcb]
    rw [← hc']; group
  obtain ⟨m, hm0⟩ := Subgroup.mem_zpowers_iff.1 ((hker _).1 h1)
  have hm : ζ' ^ m = u * a * u⁻¹ * b⁻¹ := Subtype.ext (by simpa [hζ'] using hm0)
  have hκ : u * a * u⁻¹ = ζ' ^ m * b := by
    rw [hm]; group
  have hκc : ∀ x : ↥(yMc hG).range, Commute (ζ' ^ m) x := fun x =>
    ((hζc x).symm : ζ' * x = x * ζ') |> fun e => (Commute.zpow_left (show Commute ζ' x from e) m)
  have hκ3 : (ζ' ^ m) ^ 3 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ'3, one_zpow]
  have hcube : u * a ^ 3 * u⁻¹ = b ^ 3 := by
    have : (u * a * u⁻¹) ^ 3 = u * a ^ 3 * u⁻¹ := by
      exact conj_pow
    rw [← this, hκ, (hκc b).mul_pow, hκ3, one_mul]
  refine ⟨((u⁻¹ : ↥(yMc hG).range) : MGriess), ?_⟩
  have e : a ^ 3 = u⁻¹ * b ^ 3 * u := by
    rw [← hcube]; group
  have := congrArg (fun x : ↥(yMc hG).range => (x : MGriess)) e
  simpa [ha, hb] using this

/-- **`twoB_lift`** (one-time input): every lift to `MGriess` (Y442 word `y`) of an element of `J` conjugate to
the 2b-involution `rep 2` has a power of order 2 which is `Gmat`-conjugate (through `eG`) to `xGmat` (2B). -/
theorem twoB_lift (y : ↥(commutator (YGroup 4 4 2)))
    (hy : IsConj (rep 2) (yJ y)) :
    ∃ n : ℕ, orderOf (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess y ^ n) = 2 ∧
      ∃ c : Gmat, c * eG (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess y ^ n) * c⁻¹ =
        xGmat := by
  obtain ⟨u, hu⟩ := yMc_cube_conj CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess y
    (yWordC yw yw_even_tb yw_lt_tb) (hy.symm.trans conj_tb)
  obtain ⟨c0, hc0⟩ := base_tb
  have hc : (c0 * (eG u)⁻¹) * eG (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess y ^ 3) *
      (c0 * (eG u)⁻¹)⁻¹ = xGmat := by
    rw [hu, map_mul, map_mul, map_inv, ← hc0]; group
  refine ⟨3, ?_, c0 * (eG u)⁻¹, hc⟩
  rw [← MulEquiv.orderOf_eq eG]
  set g := eG (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess y ^ 3) with hg
  set c := c0 * (eG u)⁻¹ with hcdef
  have hgx : g = c⁻¹ * xGmat * c := by rw [← hc]; group
  have h2 : g ^ 2 = 1 := by
    rw [hgx, pow_two]
    calc c⁻¹ * xGmat * c * (c⁻¹ * xGmat * c) = c⁻¹ * (xGmat * xGmat) * c := by group
      _ = 1 := by rw [xGmat_mul_self]; group
  have h1 : g ≠ 1 := by
    intro h
    rw [h] at hgx
    apply xGmat_ne_one
    have e : xGmat = c * (c⁻¹ * xGmat * c) * c⁻¹ := by group
    rw [e, ← hgx]; group
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact orderOf_eq_prime h2 h1

end Base

end CFSG.LeanEval.Ore.M
