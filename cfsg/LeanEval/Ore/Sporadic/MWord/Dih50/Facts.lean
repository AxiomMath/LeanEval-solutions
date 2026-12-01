module

public import LeanEval.Ore.Sporadic.MWord.Dih50.Final
public import LeanEval.Ore.Sporadic.MWord.Dih50.Ne0.Main

/-!
# Facts about `g50` (the Dih50 element): `g50 ^ 25 = tGmat`, `orderOf g50 = 50`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih50

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.AxisCount CFSG.YGroups.Y443 CFSG.YGroups.Y443Native
  CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore
  CFSG.AGLEmbedding.Norton.MON5_7 CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.Applications.LeanEval.Ore.Sporadic.MWord

set_option maxRecDepth 100000 in
theorem g50_pow25 : g50 ^ 25 = tGmat := by
  have E := Dih50_eq
  have g : ∀ {a b : List Native.Gen}, wordLin a = wordLin b → gw a = gw b := fun h => Subtype.ext h
  have h : gw (List.replicate 25 wG).flatten = gw tStarW := g E.2.2.2.2.1
  rw [gw_tStarW] at h
  rw [g50, ← DihGlue.gw_flatten_replicate]
  exact h

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000 in
theorem g50_pow10_ne : g50 ^ 10 ≠ 1 := by
  intro h
  have : gw (List.replicate 10 wG).flatten = gw [] := by
    rw [DihGlue.gw_flatten_replicate, gw_nil]; exact h
  have hne : wordLin (List.replicate 10 wG).flatten ≠ wordLin [] := Ne0.Ne0_eq.2
  exact hne (congrArg Subtype.val this)

theorem g50_order : orderOf g50 = 50 := by
  have h25 := g50_pow25
  have ht : tGmat ≠ 1 := by
    intro h
    have := orderOf_tGmat
    rw [h, orderOf_one] at this
    omega
  have h50 : g50 ^ 50 = 1 := by
    rw [show 50 = 25 * 2 by norm_num, pow_mul, h25]
    have h2 : tGmat ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 (by rw [orderOf_tGmat])
    exact h2
  have hd : orderOf g50 ∣ 50 := orderOf_dvd_of_pow_eq_one h50
  have hmem : orderOf g50 ∈ Nat.divisors 50 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
  rw [show Nat.divisors 50 = {1, 2, 5, 10, 25, 50} by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h
  · exfalso; apply g50_pow10_ne; rw [orderOf_eq_one_iff] at h; rw [h]; simp
  · exfalso; apply g50_pow10_ne
    exact orderOf_dvd_iff_pow_eq_one.1 (by rw [h]; norm_num)
  · exfalso; apply g50_pow10_ne
    exact orderOf_dvd_iff_pow_eq_one.1 (by rw [h]; norm_num)
  · exfalso; apply g50_pow10_ne
    exact orderOf_dvd_iff_pow_eq_one.1 (by rw [h])
  · exfalso; apply ht
    rw [← h25]; exact orderOf_dvd_iff_pow_eq_one.1 (by rw [h])
  · exact h

end CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih50
