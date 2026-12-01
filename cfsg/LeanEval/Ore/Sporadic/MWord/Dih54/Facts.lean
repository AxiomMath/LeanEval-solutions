module

public import LeanEval.Ore.Sporadic.MWord.Dih54.Final
public import LeanEval.Ore.Sporadic.MWord.Dih54.Ne0.Main

/-!
# Facts about `g54` (the Dih54 element): `g54 ^ 27 = tGmat`, `orderOf g54 = 54`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih54

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.AxisCount CFSG.YGroups.Y443 CFSG.YGroups.Y443Native
  CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore
  CFSG.AGLEmbedding.Norton.MON5_7 CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.Applications.LeanEval.Ore.Sporadic.MWord

set_option maxRecDepth 100000 in
theorem g54_pow27 : g54 ^ 27 = tGmat := by
  have E := Dih54_eq
  have g : ∀ {a b : List Native.Gen}, wordLin a = wordLin b → gw a = gw b := fun h => Subtype.ext h
  have h : gw (List.replicate 27 wG).flatten = gw tStarW := g E.2.2.2.2.1
  rw [gw_tStarW] at h
  rw [g54, ← DihGlue.gw_flatten_replicate]
  exact h

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000 in
theorem g54_pow18_ne : g54 ^ 18 ≠ 1 := by
  intro h
  have : gw (List.replicate 18 wG).flatten = gw [] := by
    rw [DihGlue.gw_flatten_replicate, gw_nil]; exact h
  have hne : wordLin (List.replicate 18 wG).flatten ≠ wordLin [] := Ne0.Ne0_eq.2
  exact hne (congrArg Subtype.val this)

theorem g54_order : orderOf g54 = 54 := by
  have h27 := g54_pow27
  have ht : tGmat ≠ 1 := by
    intro h
    have := orderOf_tGmat
    rw [h, orderOf_one] at this
    omega
  have h54 : g54 ^ 54 = 1 := by
    rw [show 54 = 27 * 2 by norm_num, pow_mul, h27]
    have h2 : tGmat ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 (by rw [orderOf_tGmat])
    exact h2
  have hd : orderOf g54 ∣ 54 := orderOf_dvd_of_pow_eq_one h54
  have hmem : orderOf g54 ∈ Nat.divisors 54 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
  rw [show Nat.divisors 54 = {1, 2, 3, 6, 9, 18, 27, 54} by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have key : orderOf g54 ∣ 18 → False := fun hdv =>
    g54_pow18_ne (orderOf_dvd_iff_pow_eq_one.1 hdv)
  rcases hmem with h | h | h | h | h | h | h | h
  · exact (key (by rw [h]; norm_num)).elim
  · exact (key (by rw [h]; norm_num)).elim
  · exact (key (by rw [h]; norm_num)).elim
  · exact (key (by rw [h]; norm_num)).elim
  · exact (key (by rw [h]; norm_num)).elim
  · exact (key (by rw [h])).elim
  · exfalso; apply ht
    rw [← h27]; exact orderOf_dvd_iff_pow_eq_one.1 (by rw [h])
  · exact h

end CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih54
