module

public import LeanEval.Ore.Sporadic.M3B.L3B.H3BChain
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBFinal

/-!
# 3B uniqueness: an order-3 element of `Gmat` not inverted by a 2A involution is conjugate to `tbw`

The corpus census of order-3 elements (`twoAPureKlein_three_Gmat`) re-run with
`Good3B y := InvertedByTwoA y ∨ IsConj tbw y` (`H3BChain`).  Thirteen of the fourteen `rootClaims` keep
their corpus witnesses; the KleinData claim `tG 3 * tbw ^ e` (`e < 3`) is the hypothesis `hK` of
`h3B_of_klein`, discharged by new kernel witnesses (`tG 3` is 3A, `tG 3 * tbw`, `tG 3 * tbw ^ 2` are 3B).
-/

public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.H3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.Open CFSG.Monster.AxisCount CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.Generated
  CFSG.Monster.B.Pinned CFSG.YGroups.Y443 CFSG.YGroups.Y443Native CFSG.Monster.Existence
open _root_.Timmesfeld.M3B (Vec E WT sigW eOf)

/-- inverted by a 2A involution, or 3B -/
@[expose] def Good3B (y : Gmat) : Prop := InvertedByTwoA y ∨ IsConj tbw y

instance : ConjInv Good3B where
  conj x c h := h.imp (fun h => invertedByTwoA_conj h c)
    (fun h => h.trans (isConj_iff.2 ⟨c, rfl⟩))

/-- Powers `tbw ^ 2` are `Good3B` (conjugate to `tbw` by `tbb₁`). -/
theorem good3B_tbw_pow (z : ℕ) (hz : z = 2) : Good3B (tbw ^ z) := by
  subst hz
  have h2 : tbb₁⁻¹ * tbw * tbb₁ = tbw ^ 2 := isAct_b₁.2
  rw [← h2]
  have := goodP_conj (Good := Good3B) (Or.inr (IsConj.refl tbw)) tbb₁⁻¹
  rwa [inv_inv] at this

/-- `Good3B` transfers along conjugacy to `tbw ^ z`. -/
theorem good3B_of_conj_pow {c r : Gmat} {z : ℕ} (h : c⁻¹ * r * c = tbw ^ z)
    (hw : Good3B (tbw ^ z)) : Good3B r := by
  rw [← h] at hw
  have := goodP_conj hw c
  simpa [mul_assoc] using this

/-- All fourteen corpus `rootClaims` are `Good3B`, given the Klein claim `hK`, the 2A property of
`tGmat` and the kernel-checked equation and move checks. -/
theorem rootGoodP_of_eqs (hK : ∀ e < 3, Good3B (tG 3 * tbw ^ e)) (ht : IsTwoA tGmat) (hE : agreeAll m3bEqs = true)
    (hM : m3bMoves.all (fun w => EdgeNoncomm.moveCheck w (aV ())) = true) :
    ∀ c ∈ rootClaims, RootGoodP Good3B c := by
  unfold m3bEqs at hE
  rw [agreeAll_append_iff] at hE
  obtain ⟨hB, hC⟩ := hE
  obtain ⟨hb1, hb2, htk, -, hstd⟩ := base_facts hB
  have hT : IsTwoA (gw tstdW) := ht.of_isConj hstd
  simp only [m3bClassEqs, agreeAll_append_iff, and_assoc] at hC
  obtain ⟨kw, iq1, cq0, c1, i1a, i1b, c1d, i20, i21, i22, k3, c3h, i3g⟩ := hC
  simp only [m3bMoves, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hM
  obtain ⟨mw, m3⟩ := hM
  have hw : Good3B tbw := Or.inr (IsConj.refl _)
  have hw1 : Good3B (tbw ^ 1) := by rw [pow_one]; exact hw
  have ht1 := htk 1 le_rfl (by norm_num)
  have ht2 := htk 2 (by norm_num) (by norm_num)
  have ht3 := htk 3 (by norm_num) le_rfl
  intro c hc
  simp only [rootClaims, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    unfold RootGoodP
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    exact hw
  ·
    unfold RootGoodP
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    rw [repG_eq, show tG 0 = 1 from ite_eq_left rfl, one_mul,
      nf_vecL_single 1 (by funext i; fin_cases i <;> simp [vecL])]
    exact Or.inl (invEqs_sound hT iq1)
  ·
    unfold RootGoodP
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    rw [repG_eq, show tG 0 = 1 from ite_eq_left rfl, one_mul,
      nf_vecL_single 0 (by funext i; fin_cases i <;> simp [vecL])]
    exact good3B_of_conj_pow (conjEqs_sound cq0) (good3B_tbw_pow 2 rfl)
  ·
    unfold RootGoodP
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    intro e he
    have hv : vecL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = vecL [] :=
      vecL_eq fun i hi => by interval_cases i <;> simp
    rw [repG_eq, hv]
    interval_cases e
    · have h := conjEqs_sound c1
      rw [gw_repW ht1] at h
      exact good3B_of_conj_pow h hw1
    · have h := invEqs_sound hT i1a
      rw [gw_repW ht1] at h
      exact Or.inl h
    · have h := invEqs_sound hT i1b
      rw [gw_repW ht1] at h
      exact Or.inl h
  ·
    unfold RootGoodP
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    have hv : vecL [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] = vecL [0, 0, 0, 1] :=
      vecL_eq fun i hi => by interval_cases i <;> simp
    have h := conjEqs_sound c1d
    rw [gw_repW ht1, pow_zero, mul_one] at h
    rw [repG_eq, hv]
    exact good3B_of_conj_pow h hw1
  ·
    unfold RootGoodP
    rw [ite_eq_left (by decide)]
    trivial
  ·
    unfold RootGoodP
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    intro e he
    have hv : vecL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = vecL [] :=
      vecL_eq fun i hi => by interval_cases i <;> simp
    rw [repG_eq, hv]
    interval_cases e
    · have h := invEqs_sound hT i20
      rw [gw_repW ht2] at h
      exact Or.inl h
    · have h := invEqs_sound hT i21
      rw [gw_repW ht2] at h
      exact Or.inl h
    · have h := invEqs_sound hT i22
      rw [gw_repW ht2] at h
      exact Or.inl h
  ·
    unfold RootGoodP
    rw [ite_eq_left (by decide)]
    trivial
  ·
    unfold RootGoodP
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    intro e he3
    have hv : vecL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = 0 := by
      funext i; fin_cases i <;> simp [vecL]
    rw [repG_eq, nf_vecL_zero hv, mul_one]
    exact hK e he3
  ·
    unfold RootGoodP
    rw [ite_eq_left (by decide)]
    trivial
  ·
    unfold RootGoodP
    rw [ite_eq_left (by decide)]
    trivial
  ·
    unfold RootGoodP
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    have h := conjEqs_sound c3h
    rw [gw_repW ht3, pow_zero, mul_one] at h
    rw [repG_eq]
    exact good3B_of_conj_pow h hw1
  ·
    unfold RootGoodP
    rw [ite_eq_left (by decide)]
    trivial
  ·
    unfold RootGoodP
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    have hv : vecL [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] = vecL [0, 1, 0, 1] :=
      vecL_eq fun i hi => by interval_cases i <;> simp
    have h := invEqs_sound hT i3g
    rw [gw_repW ht3, pow_zero, mul_one] at h
    rw [repG_eq, hv]
    exact Or.inl h

/-- 3B uniqueness, modulo the three KleinData elements -/
theorem h3B_of_klein (hK : ∀ e < 3, Good3B (tG 3 * tbw ^ e)) :
    ∀ y : Gmat, orderOf y = 3 → ¬ InvertedByTwoA y → IsConj tbw y := by
  have hE := m3bEqs_all
  have hM := m3bMoves_all
  have ht : IsTwoA tGmat := ⟨CFSG.Monster.Tri.orderOf_tGmat, natCard_centralizer_tStar⟩
  have hE' : agreeAll (m3bBaseEqs ++ m3bClassEqs) = true := hE
  obtain ⟨-, -, -, ht3, -⟩ := base_facts (agreeAll_append_iff.1 hE').1
  have hfib : ∀ k < 4, FibreRoots k := by
    intro k hk
    interval_cases k
    · exact Certificates.certificate136203
    · exact Certificates.certificate136204
    · exact Certificates.certificate136205
    · exact Certificates.certificate136206
  intro y hy hn
  have h3 : y ^ 3 = 1 := by rw [← hy]; exact pow_orderOf_eq_one y
  have h1 : y ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hy
    norm_num at hy
  rcases goodP_of_pow_three (Good := Good3B) Certificates.certificate136200
    Certificates.certificate136201 Certificates.certificate136202 hfib ht3
    (rootGoodP_of_eqs hK ht hE hM) h3 h1 with h | h
  · exact absurd h hn
  · exact h

end CFSG.LeanEval.Ore.M.H3B

end
