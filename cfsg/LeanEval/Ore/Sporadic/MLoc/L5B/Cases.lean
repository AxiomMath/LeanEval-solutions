module

public import LeanEval.Ore.Sporadic.MLoc.L5B.Shape

/-!
# `L5B`: existence of a `2B` involution commuting with small-order elements

For elements `g` of `C(tGmat)` of order `5`, or order `10` with a `2A` involution as fifth power, produce a `2B`-involution commuting with `g`. Both cases reduce to the corpus lemma `exists_twoB_comm`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 4000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.M.L5B

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint
  CFSG.LeanEval.Ore.BM CFSG.Monster.B CFSG.HardMathSupport.Dickson.I271

/-- orders `5`: a `2B` involution commutes with `g` -/
theorem twoB_of_order5 {g : Gmat} (hg : g ∈ Subgroup.centralizer ({tGmat} : Set Gmat))
    (ho : orderOf g = 5) : ∃ w : Gmat, IsConj xGmat w ∧ w * g = g * w := by
  obtain ⟨w, hw, -, hc⟩ := exists_twoB_comm hg ho
  exact ⟨w, hw, hc⟩

/-- order `10` with a `2A` involution power -/
theorem twoB_of_order10 {g : Gmat} (ho : orderOf g = 10)
    (hs : IsConj tGmat (g ^ 5)) : ∃ w : Gmat, IsConj xGmat w ∧ w * g = g * w := by
  haveI : Finite Gmat := finite_Gmat
  obtain ⟨c, hc⟩ := isConj_iff.1 hs
  set g' : Gmat := c⁻¹ * g * c⁻¹⁻¹ with hg'
  have hg'5 : g' ^ 5 = tGmat := by
    calc g' ^ 5 = c⁻¹ * g ^ 5 * c⁻¹⁻¹ := conj_pow
      _ = c⁻¹ * (c * tGmat * c⁻¹) * c⁻¹⁻¹ := by rw [hc]
      _ = tGmat := by group
  have ho' : orderOf g' = 10 := by
    have : g' = (MulAut.conj c⁻¹) g := by simp [hg', MulAut.conj_apply]
    rw [this, MulEquiv.orderOf_eq, ho]
  have hz' : orderOf (g' ^ 6) = 5 := by
    rw [orderOf_pow' _ (by norm_num), ho']; norm_num
  have hgt : Commute g' tGmat := by
    rw [← hg'5]; exact Commute.self_pow g' 5
  have hz'c : g' ^ 6 ∈ Subgroup.centralizer ({tGmat} : Set Gmat) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (hgt.pow_left 6).eq
  obtain ⟨w', hw'conj, hw'c, hw'z⟩ := exists_twoB_comm hz'c hz'
  have hw't : w' * tGmat = tGmat * w' := Subgroup.mem_centralizer_singleton_iff.1 hw'c
  have hgz : g' = g' ^ 6 * tGmat := by
    rw [← hg'5, ← pow_add]
    have : g' ^ 11 = g' := by
      rw [show 11 = 10 + 1 by norm_num, pow_add, ← ho', pow_orderOf_eq_one, one_mul, pow_one]
    exact this.symm
  have hw'g : w' * g' = g' * w' := by
    conv_lhs => rw [hgz]
    conv_rhs => rw [hgz]
    calc w' * (g' ^ 6 * tGmat) = (w' * g' ^ 6) * tGmat := by group
      _ = (g' ^ 6 * w') * tGmat := by rw [hw'z]
      _ = g' ^ 6 * (w' * tGmat) := by group
      _ = g' ^ 6 * (tGmat * w') := by rw [hw't]
      _ = g' ^ 6 * tGmat * w' := by group
  refine ⟨c * w' * c⁻¹, hw'conj.trans (isConj_iff.2 ⟨c, rfl⟩), ?_⟩
  have hgg : g = c * g' * c⁻¹ := by rw [hg']; group
  calc c * w' * c⁻¹ * g = c * (w' * g') * c⁻¹ := by rw [hgg]; group
    _ = c * (g' * w') * c⁻¹ := by rw [hw'g]
    _ = g * (c * w' * c⁻¹) := by rw [hgg]; group

end CFSG.LeanEval.Ore.M.L5B
