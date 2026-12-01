module

public import LeanEval.Ore.Lie.F4.GaussH2Base
public import LeanEval.Ore.Lie.F4.GaussAlt

/-!
# G2 base case for `4 < |K|`

Same as `lowerU_step`/`raiseV_step`/`base_case` of `GaussH2Base`, but the bad set of the
conjugation polynomial has `≤ 4` elements (instead of `2 * polySup = 6`), by selecting a good
`(j, r, c)` (`lowerAlt`, `raiseAlt`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  Polynomial

variable {K : Type} [Field K]

theorem lowerU_step_G2 (hU : UnitStr Tag.G2 K) {m : ℕ} (hm : 2 ≤ m) {U : ModGL Tag.G2 K}
    (hA : RaisesHt m (natMat Tag.G2 K (U : Module.End K (RootModule Tag.G2 K)) - 1))
    (hne : ¬ RaisesHt (m + 1) (natMat Tag.G2 K (U : Module.End K (RootModule Tag.G2 K)) - 1)) :
    ∃ (j : Fin Tag.G2.rank) (B : Finset K), B.card ≤ 4 ∧ ∀ w ∉ B,
      ¬ RaisesHt m (natMat Tag.G2 K ((yUnit Tag.G2 K j (-w) * U * yUnit Tag.G2 K j w : ModGL Tag.G2 K) :
        Module.End K (RootModule Tag.G2 K)) - 1) := by
  classical
  set A := natMat Tag.G2 K (U : Module.End K (RootModule Tag.G2 K)) - 1 with hAdef
  have hent : ∃ r c, wtF Tag.G2 r = wtF Tag.G2 c + m ∧ A r c ≠ 0 := by
    unfold RaisesHt at hne
    push Not at hne
    obtain ⟨a, c, hac, hlt⟩ := hne
    refine ⟨a, c, ?_, hac⟩
    have := hA a c hac
    push_cast at hlt this
    omega
  obtain ⟨j0, r0, c0, hsh0, hcomm0⟩ := lower_exists_j hU (by omega) A hA hent
  obtain ⟨j, r, c, hsh, hcomm, hgood⟩ := lowerAlt hU A hm j0 r0 c0 hsh0 hcomm0
  have hgood' := Ay_deg_bound (j := j) (ρ := (posEquiv Tag.G2).symm r) (γ := (posEquiv Tag.G2).symm c)
    (by simpa using hgood)
  simp only [Equiv.apply_symm_apply] at hgood'
  obtain ⟨R, hRd, hRev, hR0, hR1⟩ := y_conj_matrix_poly_D (K := K) j A r c 4 hgood'
  have hRne : R ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hR1
    exact hcomm hR1.symm
  refine ⟨j, R.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' R).trans hRd), ?_⟩
  intro w hw hRaises
  have hRw : R.eval w ≠ 0 := fun e => hw (Multiset.mem_toFinset.2 ((mem_roots hRne).2 e))
  have hY : Ymat (τ := Tag.G2) (K := K) j (-w) * Ymat j w = 1 := by
    simp only [Ymat]
    rw [← map_mul, ← Units.val_mul, ← yUnit_add, neg_add_cancel, yUnit_zero]
    simp
  have hentry : (natMat Tag.G2 K ((yUnit Tag.G2 K j (-w) * U * yUnit Tag.G2 K j w : ModGL Tag.G2 K) :
      Module.End K (RootModule Tag.G2 K)) - 1) r c = R.eval w := by
    rw [← hRev w, hAdef, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hY]
    simp only [Ymat, Units.val_mul, map_mul]
  have hne0 := hRaises r c (by rw [hentry]; exact hRw)
  omega

theorem raiseV_step_G2 (hU : UnitStr Tag.G2 K) {m : ℕ} (hm : 2 ≤ m) {V : ModGL Tag.G2 K}
    (hA : LowersHt m (natMat Tag.G2 K (V : Module.End K (RootModule Tag.G2 K)) - 1))
    (hne : ¬ LowersHt (m + 1) (natMat Tag.G2 K (V : Module.End K (RootModule Tag.G2 K)) - 1)) :
    ∃ (j : Fin Tag.G2.rank) (B : Finset K), B.card ≤ 4 ∧ ∀ w ∉ B,
      ¬ LowersHt m (natMat Tag.G2 K ((xUnit Tag.G2 K j w * V * xUnit Tag.G2 K j (-w) : ModGL Tag.G2 K) :
        Module.End K (RootModule Tag.G2 K)) - 1) := by
  classical
  set A := natMat Tag.G2 K (V : Module.End K (RootModule Tag.G2 K)) - 1 with hAdef
  have hent : ∃ r c, wtF Tag.G2 c = wtF Tag.G2 r + m ∧ A r c ≠ 0 := by
    unfold LowersHt at hne
    push Not at hne
    obtain ⟨a, c, hac, hlt⟩ := hne
    refine ⟨a, c, ?_, hac⟩
    have := hA a c hac
    push_cast at hlt this
    omega
  obtain ⟨j0, r0, c0, hsh0, hcomm0⟩ := raise_exists_j hU (by omega) A hA hent
  obtain ⟨j, r, c, hsh, hcomm, hgood⟩ := raiseAlt hU A hm j0 r0 c0 hsh0 hcomm0
  have hgood' := Ax_deg_bound (j := j) (ρ := (posEquiv Tag.G2).symm r) (γ := (posEquiv Tag.G2).symm c)
    (by simpa using hgood)
  simp only [Equiv.apply_symm_apply] at hgood'
  obtain ⟨R, hRd, hRev, hR0, hR1⟩ := x_conj_matrix_poly_D (K := K) j A r c 4 hgood'
  have hRne : R ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hR1
    exact hcomm hR1.symm
  refine ⟨j, R.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' R).trans hRd), ?_⟩
  intro w hw hLow
  have hRw : R.eval w ≠ 0 := fun e => hw (Multiset.mem_toFinset.2 ((mem_roots hRne).2 e))
  have hX : Xmat (τ := Tag.G2) (K := K) j w * Xmat j (-w) = 1 := by
    simp only [Xmat]
    rw [← map_mul, ← Units.val_mul, ← xUnit_add, add_neg_cancel, xUnit_zero]
    simp
  have hentry : (natMat Tag.G2 K ((xUnit Tag.G2 K j w * V * xUnit Tag.G2 K j (-w) : ModGL Tag.G2 K) :
      Module.End K (RootModule Tag.G2 K)) - 1) r c = R.eval w := by
    rw [← hRev w, hAdef, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hX]
    simp only [Xmat, Units.val_mul, map_mul]
  have hne0 := hLow r c (by rw [hentry]; exact hRw)
  omega

theorem lowerU_goal_G2 (hU : UnitStr Tag.G2 K) [Finite K] (hq : 4 < Nat.card K) :
    ∀ (m : ℕ) (V U : ModGL Tag.G2 K), V ∈ negUnipotent Tag.G2 K → U ∈ posUnipotent Tag.G2 K →
      RaisesHt m (natMat Tag.G2 K (U : Module.End K (RootModule Tag.G2 K)) - 1) →
      ¬ RaisesHt (m + 1) (natMat Tag.G2 K (U : Module.End K (RootModule Tag.G2 K)) - 1) → 1 ≤ m →
      Goal (V * 1 * U) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V U hV hUp hA hne hm
  by_cases hb : ∃ i : Fin Tag.G2.rank, ∃ b : K, b ≠ 0 ∧ Coord Tag.G2 K i U b
  · obtain ⟨i, b, hb0, hC⟩ := hb
    exact Goal.of_coord hV hUp hb0 hC
  · push Not at hb
    have h0 : ∀ i : Fin Tag.G2.rank, Coord Tag.G2 K i U 0 := by
      intro i
      obtain ⟨b, hCb⟩ := Coord.exists (k := i) hUp
      have : b = 0 := by_contra fun hne0 => hb i b hne0 hCb
      rwa [this] at hCb
    have h2 := raisesHt_two_of_coord_zero hUp h0
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have : m = 1 := by omega
      subst this
      exact hne h2
    obtain ⟨j, B, hBc, hB⟩ := lowerU_step_G2 hU hm2 hA hne
    have hrk : 1 ≤ Tag.G2.rank := by have := Tag.G2.rank_pos; omega
    have hlt : B.card < Nat.card K := by omega
    obtain ⟨c, n, hn, hVd⟩ := negUnipotent_decomp j hV
    by_cases hc : c = 0
    · -- V ∈ NegRad j: conjugate and recurse
      obtain ⟨w, hw⟩ := exists_notMem_finset' B hlt
      have hVn : V ∈ NegRad Tag.G2 K j := by rw [hVd, hc, yUnit_zero, one_mul]; exact hn
      have hinv : (yUnit Tag.G2 K j (-w))⁻¹ = yUnit Tag.G2 K j w := by rw [← yUnit_neg, neg_neg]
      have hV'n : yUnit Tag.G2 K j (-w) * V * yUnit Tag.G2 K j w ∈ NegRad Tag.G2 K j := by
        have := conj_mem_NegRad (yUnit_mem_levi j (-w)) hVn
        rwa [hinv] at this
      have hUR : U ∈ Rad Tag.G2 K j := by
        obtain ⟨q, hq', hUq⟩ := h0 j
        rw [hUq, xUnit_zero, mul_one]; exact hq'
      have hU'R : yUnit Tag.G2 K j (-w) * U * yUnit Tag.G2 K j w ∈ Rad Tag.G2 K j := by
        have := conj_mem_Rad (yUnit_mem_levi j (-w)) hUR
        rwa [hinv] at this
      have hU'p := Rad_le_pos j hU'R
      have hnot := hB w hw
      obtain ⟨m', hm'1, hm'm, hA', hne'⟩ := exists_exact_level
        (raisesHt_one_of_pos hU'p) m hnot
      have hG := ih m' hm'm (yUnit Tag.G2 K j (-w) * V * yUnit Tag.G2 K j w)
        (yUnit Tag.G2 K j (-w) * U * yUnit Tag.G2 K j w) (NegRad_le_neg j hV'n) hU'p hA' hne' hm'1
      refine Goal.conj (kk := yUnit Tag.G2 K j (-w)) (yUnit_mem_adjointGroup j _) ?_
      have : yUnit Tag.G2 K j (-w) * (V * 1 * U) * (yUnit Tag.G2 K j (-w))⁻¹ =
          (yUnit Tag.G2 K j (-w) * V * (yUnit Tag.G2 K j (-w))⁻¹) * 1 *
            (yUnit Tag.G2 K j (-w) * U * (yUnit Tag.G2 K j (-w))⁻¹) := by group
      rw [this, hinv]; exact hG
    · have hq3 : 3 < Nat.card K := by
        omega
      obtain ⟨kk, hkk, hgood⟩ := fix_nondegenerate hq3 j (T := 1) (one_mem _) hn hVd (h0 j) 1
        (fun x => by simp) (by simpa using hc)
      exact ⟨kk, hkk, j, hgood⟩

theorem raiseV_goal_G2 (hU : UnitStr Tag.G2 K) [Finite K] (hq : 4 < Nat.card K) :
    ∀ (m : ℕ) (V : ModGL Tag.G2 K), V ∈ negUnipotent Tag.G2 K →
      LowersHt m (natMat Tag.G2 K (V : Module.End K (RootModule Tag.G2 K)) - 1) →
      ¬ LowersHt (m + 1) (natMat Tag.G2 K (V : Module.End K (RootModule Tag.G2 K)) - 1) → 1 ≤ m →
      Goal (V * 1 * 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V hV hA hne hm
  have hq3 : 3 < Nat.card K := by omega
  have hC1 : ∀ j : Fin Tag.G2.rank, Coord Tag.G2 K j (1 : ModGL Tag.G2 K) 0 := fun j =>
    ⟨1, one_mem _, by rw [xUnit_zero]; simp⟩
  by_cases hex : ∃ j : Fin Tag.G2.rank, ∃ c : K, ∃ n ∈ NegRad Tag.G2 K j, V = yUnit Tag.G2 K j c * n ∧ c ≠ 0
  · obtain ⟨j, c, n, hn, hVd, hc⟩ := hex
    obtain ⟨kk, hkk, hgood⟩ := fix_nondegenerate hq3 j (T := 1) (one_mem _) hn hVd (hC1 j) 1
      (fun x => by simp) (by simpa using hc)
    exact ⟨kk, hkk, j, hgood⟩
  · push Not at hex
    have h0 : ∀ j : Fin Tag.G2.rank, V ∈ NegRad Tag.G2 K j := by
      intro j
      obtain ⟨c, n, hn, hVd⟩ := negUnipotent_decomp j hV
      have hc : c = 0 := hex j c n hn hVd
      rw [hVd, hc, yUnit_zero, one_mul]; exact hn
    have h2 := lowersHt_two_of_negRad hV h0
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have : m = 1 := by omega
      subst this
      exact hne h2
    obtain ⟨j, B, hBc, hB⟩ := raiseV_step_G2 hU hm2 hA hne
    have hrk : 1 ≤ Tag.G2.rank := by have := Tag.G2.rank_pos; omega
    have hlt : B.card < Nat.card K := by omega
    obtain ⟨w, hw⟩ := exists_notMem_finset' B hlt
    have hinv : (xUnit Tag.G2 K j w)⁻¹ = xUnit Tag.G2 K j (-w) := (xUnit_neg j w).symm
    have hV'n : xUnit Tag.G2 K j w * V * xUnit Tag.G2 K j (-w) ∈ NegRad Tag.G2 K j := by
      have := conj_mem_NegRad (xUnit_mem_levi j w) (h0 j)
      rwa [hinv] at this
    have hV'neg := NegRad_le_neg j hV'n
    have hnot := hB w hw
    obtain ⟨m', hm'1, hm'm, hA', hne'⟩ := exists_exact_level_low
      (lowersHt_one_of_neg hV'neg) m hnot
    have hG := ih m' hm'm (xUnit Tag.G2 K j w * V * xUnit Tag.G2 K j (-w)) hV'neg hA' hne' hm'1
    refine Goal.conj (kk := xUnit Tag.G2 K j w) (xUnit_mem_adjointGroup j _) ?_
    have : xUnit Tag.G2 K j w * (V * 1 * 1) * (xUnit Tag.G2 K j w)⁻¹ =
        (xUnit Tag.G2 K j w * V * xUnit Tag.G2 K j (-w)) * 1 * 1 := by rw [hinv]; group
    rw [this]; exact hG

theorem base_case_G2 (hU : UnitStr Tag.G2 K) [Finite K] (hq : 4 < Nat.card K)
    (g : adjointGroup Tag.G2 K) (hg : g ∉ Subgroup.center (adjointGroup Tag.G2 K))
    (hΔ : bigCellDet (natMat Tag.G2 K (g.1 : Module.End K (RootModule Tag.G2 K))) ≠ 0) :
    ∃ (kk : adjointGroup Tag.G2 K) (i : Fin Tag.G2.rank),
      GoodAt ((kk * g * kk⁻¹ : adjointGroup Tag.G2 K).1 : ModGL Tag.G2 K) {i} := by
  classical
  obtain ⟨t, ht, cm, cp, hz⟩ := cell_decomp_torus g.2 hΔ
  have hq3 : 3 < Nat.card K := by omega
  have hVn : (nLong K)⁻¹ * uProd K cm * nLong K ∈ negUnipotent Tag.G2 K :=
    conj_mem_negUnipotent (uProd_mem_posUnipotent cm)
  have hUp : uProd K cp ∈ posUnipotent Tag.G2 K := uProd_mem_posUnipotent cp
  set V := (nLong K)⁻¹ * uProd K cm * nLong K with hVdef
  set U := uProd K cp with hUdef
  suffices hG : Goal (g.1 : ModGL Tag.G2 K) by
    obtain ⟨kk, hkk, i, hgood⟩ := hG
    exact ⟨⟨kk, hkk⟩, i, hgood⟩
  by_contra hGoal
  have hdeg : ∀ j : Fin Tag.G2.rank, Coord Tag.G2 K j U 0 ∧ V ∈ NegRad Tag.G2 K j ∧
      ∀ x, t⁻¹ * xUnit Tag.G2 K j x * t⁻¹⁻¹ = xUnit Tag.G2 K j x := by
    intro j
    obtain ⟨c, n, hn, hVd⟩ := negUnipotent_decomp j hVn
    obtain ⟨b, hb⟩ := Coord.exists (k := j) hUp
    obtain ⟨ε', hε'⟩ := (torus_conj_xy j (inv_mem ht)).1
    by_cases hnd : ¬ (b = 0 ∧ c = 0 ∧ (ε' : K) = 1)
    · exfalso
      obtain ⟨kk, hkk, hgood⟩ := fix_nondegenerate hq3 j ht hn hVd hb ε' hε' hnd
      rw [hz] at hGoal
      exact hGoal ⟨kk, hkk, j, hgood⟩
    · push Not at hnd
      obtain ⟨hb0, hc0, hε1⟩ := hnd
      refine ⟨by rw [hb0] at hb; exact hb, ?_, fun x => ?_⟩
      · rw [hVd, hc0, yUnit_zero, one_mul]; exact hn
      · rw [hε' x, hε1]; simp
  have ht1 : t = 1 := by
    exact torus_eq_one_of_commute ht (fun j x => (hdeg j).2.2 x)
  have hU0 : ∀ j, Coord Tag.G2 K j U 0 := fun j => (hdeg j).1
  have hV0 : ∀ j, V ∈ NegRad Tag.G2 K j := fun j => (hdeg j).2.1
  rw [ht1] at hz
  by_cases hU1 : U = 1
  · by_cases hV1 : V = 1
    · apply hg
      have : g = 1 := Subtype.ext (by rw [hz, hU1, hV1]; simp)
      rw [this]; exact one_mem _
    · obtain ⟨n, hn⟩ := exists_not_lowers hV1
      obtain ⟨m, hm1, -, hA, hne⟩ := exists_exact_level_low (lowersHt_one_of_neg hVn) n hn
      apply hGoal
      rw [hz, hU1]
      exact raiseV_goal_G2 hU hq m V hVn hA hne hm1
  · obtain ⟨n, hn⟩ := exists_not_raises hU1
    obtain ⟨m, hm1, -, hA, hne⟩ := exists_exact_level (raisesHt_one_of_pos hUp) n hn
    apply hGoal
    rw [hz]
    exact lowerU_goal_G2 hU hq m V U hVn hUp hA hne hm1

end CFSG.LeanEval.Ore.Chev
