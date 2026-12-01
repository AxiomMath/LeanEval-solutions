module

public import LeanEval.Ore.Sporadic.M3B.StepZW0
public import LeanEval.Ore.Sporadic.M3B.ConjW
public import LeanEval.Ore.Sporadic.M3B.IdQz.Main
public import LeanEval.Ore.Sporadic.M3B.IdQw.Main

/-!
# M3B P13: `|C(zH0) ∩ C(tbw)| ≤ 6 |Suz|` and `|C(wH0) ∩ C(tbw)| ≤ 2^14 3^9 5`

(`6 * 448345497600 = 2 · |C_{Co1}(3A)|` and `2^14 3^9 5 = 2^7 · |C_{Co1}(3C)|`.)  Both depend on the `Bridge`
hypothesis (link of the corpus generators with their native words).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B

open Module CFSG.Monster.AxisCount CFSG.Blueprint CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.LeanEval.Ore.M CFSG.Applications.LeanEval.Ore.Sporadic.M3B CFSG.YGroups.Y443

theorem pow3_of_conj (hz t tp : Gmat) (ht3 : t ^ 3 = 1) (h : hz * t = tp * hz) : tp ^ 3 = 1 := by
  have e : tp = hz * t * hz⁻¹ := by rw [h, mul_inv_cancel_right]
  rw [e]
  rw [conj_pow, ht3]; group

theorem hk_pairs_z : ∀ t : ℕ, t < 24 → IdQz.pp.getD t ([], []) = actPair MzTab epsZ tpzN t := by
  intro t ht
  interval_cases t <;> rfl

theorem hk_pairs_w : ∀ t : ℕ, t < 24 → IdQw.pp.getD t ([], []) = actPair MwTab epsW tpwN t := by
  intro t ht
  interval_cases t <;> rfl

theorem act_words (M : List (List Bool)) (eps : List Bool) (tp : List Native.Gen) (j : ℕ)
    (h : wordLin (actPair M eps tp j).1 = wordLin (actPair M eps tp j).2) :
    gw tp * gw (rLet j) = gw (actWord M eps j) * gw tp := by
  have h' : gw (actPair M eps tp j).1 = gw (actPair M eps tp j).2 := Subtype.ext h
  simp only [actPair] at h'
  rw [gw_append, gw_append] at h'
  exact h'

theorem tpzH0_memH : tpzH0 ∈ HmatG := mem_HmatG_of_comm _ tpzH0_comm

theorem tpwH0_memH : gw tpwN ∈ HmatG := mem_HmatG_of_comm _ tpwH0_comm

/-- **Step Z (i)**: `|C(zH0) ∩ C(tbw)| ≤ 6 |Suz|` -/
theorem card_centralizer_zH0_le (hB : Bridge) :
    Nat.card ↥(Subgroup.centralizer ({zH0} : Set Gmat) ⊓ Subgroup.centralizer ({tbw} : Set Gmat)) ≤
      6 * 448345497600 := by
  have h := card_cent_le_generic zH0 hzH0 ⟨tpzH0, tpzH0_memH⟩ MzTab epsZ 0 1345036492800
    zH0_conj (tpzH0_def hB)
    (pow3_of_conj _ _ _ tbw_pow_three (tpzH0_def hB))
    (fun j hj => by
      have := IdQz.eqW j hj
      rw [hk_pairs_z j hj] at this
      exact act_words MzTab epsZ tpzN j this)
    fixdim_Mz (by norm_num) (fun c h3 hd => cent_3A c h3 hd)
  refine h.trans (le_of_eq ?_)
  norm_num

/-- **Step W (i)**: `|C(wH0) ∩ C(tbw)| ≤ 2^14 3^9 5` -/
theorem card_centralizer_wH0_le (hB : Bridge) :
    Nat.card ↥(Subgroup.centralizer ({wH0} : Set Gmat) ⊓ Subgroup.centralizer ({tbw} : Set Gmat)) ≤
      2 ^ 14 * 3 ^ 9 * 5 := by
  have h := card_cent_le_generic wH0 (gw hwN) ⟨gw tpwN, tpwH0_memH⟩ MwTab epsW 6 12597120
    wH0_conj (wH0_tp hB)
    (pow3_of_conj _ _ _ tbw_pow_three (wH0_tp hB))
    (fun j hj => by
      have := IdQw.eqW j hj
      rw [hk_pairs_w j hj] at this
      exact act_words MwTab epsW tpwN j this)
    fixdim_Mw (by norm_num) (fun c h3 hd => cent_3C c h3 hd)
  refine h.trans (le_of_eq ?_)
  norm_num

end CFSG.LeanEval.Ore.M3B
