module

public import LeanEval.Ore.Sporadic.MWord.Dih78.Final
public import LeanEval.Ore.Sporadic.MWord.Dih78.Ne0.Main

/-!
# Facts about `g78` (the Dih78 element): `g78 ^ 39 = tGmat`, `orderOf g78 = 78`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih78

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.AxisCount CFSG.YGroups.Y443 CFSG.YGroups.Y443Native
  CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore
  CFSG.AGLEmbedding.Norton.MON5_7 CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.Applications.LeanEval.Ore.Sporadic.MWord

set_option maxRecDepth 100000 in
theorem g78_pow39 : g78 ^ 39 = tGmat := by
  have E := Dih78_eq
  have g : ∀ {a b : List Native.Gen}, wordLin a = wordLin b → gw a = gw b := fun h => Subtype.ext h
  have h : gw (List.replicate 39 wG).flatten = gw tStarW := g E.2.2.2.2.1
  rw [gw_tStarW] at h
  rw [g78, ← DihGlue.gw_flatten_replicate]
  exact h

set_option maxRecDepth 100000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000 in
theorem g78_pow_ne (n : ℕ) (hn : n = 26 ∨ n = 6) : g78 ^ n ≠ 1 := by
  intro h
  have : gw (List.replicate n wG).flatten = gw [] := by
    rw [DihGlue.gw_flatten_replicate, gw_nil]; exact h
  have hne : wordLin (List.replicate n wG).flatten ≠ wordLin [] := by
    rcases hn with rfl | rfl
    · exact Ne0.Ne0_eq.2.1
    · exact Ne0.Ne0_eq.2.2
  exact hne (congrArg Subtype.val this)

theorem g78_order : orderOf g78 = 78 := by
  have h39 := g78_pow39
  have ht : tGmat ≠ 1 := by
    intro h
    have := orderOf_tGmat
    rw [h, orderOf_one] at this
    omega
  have h78 : g78 ^ 78 = 1 := by
    rw [show 78 = 39 * 2 by norm_num, pow_mul, h39]
    have h2 : tGmat ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 (by rw [orderOf_tGmat])
    exact h2
  have hd : orderOf g78 ∣ 78 := orderOf_dvd_of_pow_eq_one h78
  have hmem : orderOf g78 ∈ Nat.divisors 78 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
  rw [show Nat.divisors 78 = {1, 2, 3, 6, 13, 26, 39, 78} by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have key : ∀ n, n = 26 ∨ n = 6 → orderOf g78 ∣ n → False := fun n hn hdv =>
    g78_pow_ne n hn (orderOf_dvd_iff_pow_eq_one.1 hdv)
  rcases hmem with h | h | h | h | h | h | h | h
  · exact (key 6 (Or.inr rfl) (by rw [h]; norm_num)).elim
  · exact (key 6 (Or.inr rfl) (by rw [h]; norm_num)).elim
  · exact (key 6 (Or.inr rfl) (by rw [h]; norm_num)).elim
  · exact (key 6 (Or.inr rfl) (by rw [h])).elim
  · exact (key 26 (Or.inl rfl) (by rw [h]; norm_num)).elim
  · exact (key 26 (Or.inl rfl) (by rw [h])).elim
  · exfalso; apply ht
    rw [← h39]; exact orderOf_dvd_iff_pow_eq_one.1 (by rw [h])
  · exact h

/-- an involution inverting an element `z` of odd order `39` makes `z` a commutator -/
theorem mem_commutatorSet_of_inv {G : Type*} [Group G] {b z : G} (hb : b * b = 1)
    (hz : b * z * b = z⁻¹) (h39 : z ^ 39 = 1) : z ∈ commutatorSet G := by
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  refine ⟨b, z ^ 19, ?_⟩
  have h38 : z ^ 38 = z⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]; exact h39
  have h1 : b * z ^ 19 * b⁻¹ = (z⁻¹) ^ 19 := by
    rw [← conj_pow, hb', hz]
  rw [commutatorElement_def, h1, inv_pow, ← mul_inv_rev, ← pow_add, inv_eq_iff_eq_inv]
  simpa using h38

set_option maxRecDepth 100000 in
/-- `g78 ^ 40` (of order `39`) is a commutator: it is inverted by the involution `gw wB`. -/
theorem g78_pow40_comm : g78 ^ 40 ∈ commutatorSet Gmat := by
  have E := Dih78_eq
  have g : ∀ {a b : List Native.Gen}, wordLin a = wordLin b → gw a = gw b := fun h => Subtype.ext h
  have e0 : gw (wG ++ wGi) = gw [] := g E.1
  have e1 : gw (wB ++ wB) = gw [] := g E.2.1
  have e2 : gw (wB ++ wG ++ wB) = gw wGi := g E.2.2.1
  have hGi : gw wGi = (gw wG)⁻¹ := by
    rw [gw_append, gw_nil] at e0; exact eq_inv_of_mul_eq_one_left e0
  have hB : gw wB * gw wB = 1 := by simpa [gw_append, gw_nil] using e1
  have hBi : (gw wB)⁻¹ = gw wB := inv_eq_of_mul_eq_one_right hB
  have hinv : gw wB * g78 * gw wB = g78⁻¹ := by
    show gw wB * gw wG * gw wB = (gw wG)⁻¹
    rw [← hGi, ← e2]; simp [gw_append, mul_assoc]
  have h1 : gw wB * g78 * (gw wB)⁻¹ = g78⁻¹ := by rw [hBi]; exact hinv
  have hz : gw wB * g78 ^ 40 * gw wB = (g78 ^ 40)⁻¹ := by
    have h2 : gw wB * g78 ^ 40 * (gw wB)⁻¹ = (g78 ^ 40)⁻¹ := by rw [← conj_pow, h1, inv_pow]
    rwa [hBi] at h2
  refine mem_commutatorSet_of_inv hB hz ?_
  have h78 : g78 ^ 78 = 1 := by
    have := pow_orderOf_eq_one g78; rwa [g78_order] at this
  rw [← pow_mul, show 40 * 39 = 78 * 20 by norm_num, pow_mul, h78, one_pow]

end CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih78
