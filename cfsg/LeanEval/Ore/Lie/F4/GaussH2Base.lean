module

public import LeanEval.Ore.Lie.F4.GaussH2Lvl
public import LeanEval.Ore.Lie.F4.GaussH2Fix
public import LeanEval.Ore.Lie.F4.GaussH2Deg
public import LeanEval.Ore.Lie.F4.GaussH2T1

/-!
# H2′ base case (owner: lead/step2 worker)

`base_case`: a non-central cell element has a cell conjugate with one nonzero `U⁺` simple
coordinate.  Proof: (a) a non-degenerate index is fixed by one `x_j`-step (`fix_nondegenerate`);
(b) otherwise `T=1`, and `V U` with `U ≠ 1` is handled by lowering the height level of `U` by
`y_j`-conjugations (`lowerU_*`, uses `lower_exists_j`); `U = 1`, `V ≠ 1` by raising `V` with
`x_j` (`raiseV_*`, uses `raise_exists_j`); `U = V = 1` is central.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  Polynomial

variable {τ : Tag} {K : Type} [Field K]

/-- Some conjugate of `h` has a nonzero `U⁺` simple coordinate. -/
@[expose] def Goal (h : ModGL τ K) : Prop :=
  ∃ kk ∈ adjointGroup τ K, ∃ i : Fin τ.rank, GoodAt (kk * h * kk⁻¹) {i}

theorem Goal.conj {h kk : ModGL τ K} (hkk : kk ∈ adjointGroup τ K)
    (hg : Goal (kk * h * kk⁻¹)) : Goal h := by
  obtain ⟨k2, hk2, i, hgood⟩ := hg
  refine ⟨k2 * kk, mul_mem hk2 hkk, i, ?_⟩
  have : k2 * kk * h * (k2 * kk)⁻¹ = k2 * (kk * h * kk⁻¹) * k2⁻¹ := by group
  rw [this]; exact hgood

theorem Goal.of_coord {V U : ModGL τ K} (hV : V ∈ negUnipotent τ K) (hU : U ∈ posUnipotent τ K)
    {i : Fin τ.rank} {b : K} (hb : b ≠ 0) (hC : Coord τ K i U b) : Goal (V * 1 * U) := by
  refine ⟨1, one_mem _, i, V, 1, U, hV, one_mem _, hU, by simp, ?_⟩
  intro k hk
  rw [Finset.mem_singleton] at hk
  subst hk
  exact ⟨b, hb, hC⟩

theorem RaisesHt.mono {m n : ℕ} {A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K} (h : RaisesHt m A)
    (hmn : n ≤ m) : RaisesHt n A := by
  intro a c hac
  have := h a c hac
  have h2 : (n : ℤ) ≤ (m : ℤ) := by exact_mod_cast hmn
  omega

/-- Exact level: if `A` raises by `1` but not by `n`, some `m < n` is an exact level. -/
theorem exists_exact_level {A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K} (h1 : RaisesHt 1 A) :
    ∀ n : ℕ, ¬ RaisesHt n A → ∃ m, 1 ≤ m ∧ m < n ∧ RaisesHt m A ∧ ¬ RaisesHt (m + 1) A := by
  intro n
  induction n with
  | zero => intro h; exact absurd (RaisesHt.mono h1 (by omega)) h
  | succ n ih =>
    intro h
    by_cases hn : RaisesHt n A
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact absurd h1 (by simpa using h)
      · exact ⟨n, hpos, Nat.lt_succ_self n, hn, h⟩
    · obtain ⟨m, hm1, hmn, h2, h3⟩ := ih hn
      exact ⟨m, hm1, Nat.lt_succ_of_lt hmn, h2, h3⟩

theorem lowerU_step (hU : UnitStr τ K) {m : ℕ} (hm : 2 ≤ m) {U : ModGL τ K}
    (hA : RaisesHt m (natMat τ K (U : Module.End K (RootModule τ K)) - 1))
    (hne : ¬ RaisesHt (m + 1) (natMat τ K (U : Module.End K (RootModule τ K)) - 1)) :
    ∃ (j : Fin τ.rank) (B : Finset K), B.card ≤ 2 * polySup τ ∧ ∀ w ∉ B,
      ¬ RaisesHt m (natMat τ K ((yUnit τ K j (-w) * U * yUnit τ K j w : ModGL τ K) :
        Module.End K (RootModule τ K)) - 1) := by
  classical
  set A := natMat τ K (U : Module.End K (RootModule τ K)) - 1 with hAdef
  have hent : ∃ r c, wtF τ r = wtF τ c + m ∧ A r c ≠ 0 := by
    unfold RaisesHt at hne
    push Not at hne
    obtain ⟨a, c, hac, hlt⟩ := hne
    refine ⟨a, c, ?_, hac⟩
    have := hA a c hac
    push_cast at hlt this
    omega
  obtain ⟨j, r, c, hsh, hcomm⟩ := lower_exists_j hU (by omega) A hA hent
  obtain ⟨R, hRd, hRev, hR0, hR1⟩ := y_conj_matrix_poly (K := K) j A r c
  have hRne : R ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hR1
    exact hcomm hR1.symm
  refine ⟨j, R.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' R).trans hRd), ?_⟩
  intro w hw hRaises
  have hRw : R.eval w ≠ 0 := fun e => hw (Multiset.mem_toFinset.2 ((mem_roots hRne).2 e))
  have hY : Ymat (τ := τ) (K := K) j (-w) * Ymat j w = 1 := by
    simp only [Ymat]
    rw [← map_mul, ← Units.val_mul, ← yUnit_add, neg_add_cancel, yUnit_zero]
    simp
  have hentry : (natMat τ K ((yUnit τ K j (-w) * U * yUnit τ K j w : ModGL τ K) :
      Module.End K (RootModule τ K)) - 1) r c = R.eval w := by
    rw [← hRev w, hAdef, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hY]
    simp only [Ymat, Units.val_mul, map_mul]
  have hne0 := hRaises r c (by rw [hentry]; exact hRw)
  omega

theorem lowerU_goal (hU : UnitStr τ K) [Finite K] (hq : H2q τ < Nat.card K) :
    ∀ (m : ℕ) (V U : ModGL τ K), V ∈ negUnipotent τ K → U ∈ posUnipotent τ K →
      RaisesHt m (natMat τ K (U : Module.End K (RootModule τ K)) - 1) →
      ¬ RaisesHt (m + 1) (natMat τ K (U : Module.End K (RootModule τ K)) - 1) → 1 ≤ m →
      Goal (V * 1 * U) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V U hV hUp hA hne hm
  by_cases hb : ∃ i : Fin τ.rank, ∃ b : K, b ≠ 0 ∧ Coord τ K i U b
  · obtain ⟨i, b, hb0, hC⟩ := hb
    exact Goal.of_coord hV hUp hb0 hC
  · push Not at hb
    have h0 : ∀ i : Fin τ.rank, Coord τ K i U 0 := by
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
    obtain ⟨j, B, hBc, hB⟩ := lowerU_step hU hm2 hA hne
    have hrk : 1 ≤ τ.rank := by have := τ.rank_pos; omega
    have hlt : B.card < Nat.card K := by
      have h1 : 2 * polySup τ ≤ H2q τ := two_polySup_le_H2q τ
      omega
    obtain ⟨c, n, hn, hVd⟩ := negUnipotent_decomp j hV
    by_cases hc : c = 0
    · -- V ∈ NegRad j: conjugate and recurse
      obtain ⟨w, hw⟩ := exists_notMem_finset' B hlt
      have hVn : V ∈ NegRad τ K j := by rw [hVd, hc, yUnit_zero, one_mul]; exact hn
      have hinv : (yUnit τ K j (-w))⁻¹ = yUnit τ K j w := by rw [← yUnit_neg, neg_neg]
      have hV'n : yUnit τ K j (-w) * V * yUnit τ K j w ∈ NegRad τ K j := by
        have := conj_mem_NegRad (yUnit_mem_levi j (-w)) hVn
        rwa [hinv] at this
      have hUR : U ∈ Rad τ K j := by
        obtain ⟨q, hq', hUq⟩ := h0 j
        rw [hUq, xUnit_zero, mul_one]; exact hq'
      have hU'R : yUnit τ K j (-w) * U * yUnit τ K j w ∈ Rad τ K j := by
        have := conj_mem_Rad (yUnit_mem_levi j (-w)) hUR
        rwa [hinv] at this
      have hU'p := Rad_le_pos j hU'R
      have hnot := hB w hw
      obtain ⟨m', hm'1, hm'm, hA', hne'⟩ := exists_exact_level
        (raisesHt_one_of_pos hU'p) m hnot
      have hG := ih m' hm'm (yUnit τ K j (-w) * V * yUnit τ K j w)
        (yUnit τ K j (-w) * U * yUnit τ K j w) (NegRad_le_neg j hV'n) hU'p hA' hne' hm'1
      refine Goal.conj (kk := yUnit τ K j (-w)) (yUnit_mem_adjointGroup j _) ?_
      have : yUnit τ K j (-w) * (V * 1 * U) * (yUnit τ K j (-w))⁻¹ =
          (yUnit τ K j (-w) * V * (yUnit τ K j (-w))⁻¹) * 1 *
            (yUnit τ K j (-w) * U * (yUnit τ K j (-w))⁻¹) := by group
      rw [this, hinv]; exact hG
    · have hq3 : 3 < Nat.card K := by
        have : 3 ≤ H2q τ := three_le_H2q τ
        omega
      obtain ⟨kk, hkk, hgood⟩ := fix_nondegenerate hq3 j (T := 1) (one_mem _) hn hVd (h0 j) 1
        (fun x => by simp) (by simpa using hc)
      exact ⟨kk, hkk, j, hgood⟩

theorem LowersHt.mono {m n : ℕ} {A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K} (h : LowersHt m A)
    (hmn : n ≤ m) : LowersHt n A := by
  intro a c hac
  have := h a c hac
  have h2 : (n : ℤ) ≤ (m : ℤ) := by exact_mod_cast hmn
  omega

theorem exists_exact_level_low {A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K} (h1 : LowersHt 1 A) :
    ∀ n : ℕ, ¬ LowersHt n A → ∃ m, 1 ≤ m ∧ m < n ∧ LowersHt m A ∧ ¬ LowersHt (m + 1) A := by
  intro n
  induction n with
  | zero => intro h; exact absurd (LowersHt.mono h1 (by omega)) h
  | succ n ih =>
    intro h
    by_cases hn : LowersHt n A
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact absurd h1 (by simpa using h)
      · exact ⟨n, hpos, Nat.lt_succ_self n, hn, h⟩
    · obtain ⟨m, hm1, hmn, h2, h3⟩ := ih hn
      exact ⟨m, hm1, Nat.lt_succ_of_lt hmn, h2, h3⟩

theorem exists_not_raises {U : ModGL τ K} (hU : U ≠ 1) :
    ∃ n : ℕ, ¬ RaisesHt n (natMat τ K (U : Module.End K (RootModule τ K)) - 1) := by
  by_contra hcon
  push Not at hcon
  apply hU
  have : natMat τ K (U : Module.End K (RootModule τ K)) = 1 := by
    ext a c
    by_contra hne
    have hne' : (natMat τ K (U : Module.End K (RootModule τ K)) - 1) a c ≠ 0 := by
      simpa [Matrix.sub_apply, sub_eq_zero] using hne
    have := hcon ((wtF τ a - wtF τ c).toNat + 1) a c hne'
    omega
  apply Units.ext
  apply (natMat τ K).injective
  simpa using this

theorem exists_not_lowers {V : ModGL τ K} (hV : V ≠ 1) :
    ∃ n : ℕ, ¬ LowersHt n (natMat τ K (V : Module.End K (RootModule τ K)) - 1) := by
  by_contra hcon
  push Not at hcon
  apply hV
  have : natMat τ K (V : Module.End K (RootModule τ K)) = 1 := by
    ext a c
    by_contra hne
    have hne' : (natMat τ K (V : Module.End K (RootModule τ K)) - 1) a c ≠ 0 := by
      simpa [Matrix.sub_apply, sub_eq_zero] using hne
    have := hcon ((wtF τ c - wtF τ a).toNat + 1) a c hne'
    omega
  apply Units.ext
  apply (natMat τ K).injective
  simpa using this

theorem raiseV_step (hU : UnitStr τ K) {m : ℕ} (hm : 2 ≤ m) {V : ModGL τ K}
    (hA : LowersHt m (natMat τ K (V : Module.End K (RootModule τ K)) - 1))
    (hne : ¬ LowersHt (m + 1) (natMat τ K (V : Module.End K (RootModule τ K)) - 1)) :
    ∃ (j : Fin τ.rank) (B : Finset K), B.card ≤ 2 * polySupX τ ∧ ∀ w ∉ B,
      ¬ LowersHt m (natMat τ K ((xUnit τ K j w * V * xUnit τ K j (-w) : ModGL τ K) :
        Module.End K (RootModule τ K)) - 1) := by
  classical
  set A := natMat τ K (V : Module.End K (RootModule τ K)) - 1 with hAdef
  have hent : ∃ r c, wtF τ c = wtF τ r + m ∧ A r c ≠ 0 := by
    unfold LowersHt at hne
    push Not at hne
    obtain ⟨a, c, hac, hlt⟩ := hne
    refine ⟨a, c, ?_, hac⟩
    have := hA a c hac
    push_cast at hlt this
    omega
  obtain ⟨j, r, c, hsh, hcomm⟩ := raise_exists_j hU (by omega) A hA hent
  obtain ⟨R, hRd, hRev, hR0, hR1⟩ := x_conj_matrix_poly (K := K) j A r c
  have hRne : R ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hR1
    exact hcomm hR1.symm
  refine ⟨j, R.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' R).trans hRd), ?_⟩
  intro w hw hLow
  have hRw : R.eval w ≠ 0 := fun e => hw (Multiset.mem_toFinset.2 ((mem_roots hRne).2 e))
  have hX : Xmat (τ := τ) (K := K) j w * Xmat j (-w) = 1 := by
    simp only [Xmat]
    rw [← map_mul, ← Units.val_mul, ← xUnit_add, add_neg_cancel, xUnit_zero]
    simp
  have hentry : (natMat τ K ((xUnit τ K j w * V * xUnit τ K j (-w) : ModGL τ K) :
      Module.End K (RootModule τ K)) - 1) r c = R.eval w := by
    rw [← hRev w, hAdef, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hX]
    simp only [Xmat, Units.val_mul, map_mul]
  have hne0 := hLow r c (by rw [hentry]; exact hRw)
  omega

/-- Mirror of `lowerU_goal`: raise the level of `V ∈ U⁻` by `x_j`-conjugations. -/
theorem raiseV_goal (hU : UnitStr τ K) [Finite K] (hq : H2q τ < Nat.card K) :
    ∀ (m : ℕ) (V : ModGL τ K), V ∈ negUnipotent τ K →
      LowersHt m (natMat τ K (V : Module.End K (RootModule τ K)) - 1) →
      ¬ LowersHt (m + 1) (natMat τ K (V : Module.End K (RootModule τ K)) - 1) → 1 ≤ m →
      Goal (V * 1 * 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V hV hA hne hm
  have hq3 : 3 < Nat.card K := by
    have : 3 ≤ H2q τ := three_le_H2q τ
    omega
  have hC1 : ∀ j : Fin τ.rank, Coord τ K j (1 : ModGL τ K) 0 := fun j =>
    ⟨1, one_mem _, by rw [xUnit_zero]; simp⟩
  by_cases hex : ∃ j : Fin τ.rank, ∃ c : K, ∃ n ∈ NegRad τ K j, V = yUnit τ K j c * n ∧ c ≠ 0
  · obtain ⟨j, c, n, hn, hVd, hc⟩ := hex
    obtain ⟨kk, hkk, hgood⟩ := fix_nondegenerate hq3 j (T := 1) (one_mem _) hn hVd (hC1 j) 1
      (fun x => by simp) (by simpa using hc)
    exact ⟨kk, hkk, j, hgood⟩
  · push Not at hex
    have h0 : ∀ j : Fin τ.rank, V ∈ NegRad τ K j := by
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
    obtain ⟨j, B, hBc, hB⟩ := raiseV_step hU hm2 hA hne
    have hrk : 1 ≤ τ.rank := by have := τ.rank_pos; omega
    have hlt : B.card < Nat.card K := by
      have h1 : 2 * polySupX τ ≤ H2q τ := two_polySupX_le_H2q τ
      omega
    obtain ⟨w, hw⟩ := exists_notMem_finset' B hlt
    have hinv : (xUnit τ K j w)⁻¹ = xUnit τ K j (-w) := (xUnit_neg j w).symm
    have hV'n : xUnit τ K j w * V * xUnit τ K j (-w) ∈ NegRad τ K j := by
      have := conj_mem_NegRad (xUnit_mem_levi j w) (h0 j)
      rwa [hinv] at this
    have hV'neg := NegRad_le_neg j hV'n
    have hnot := hB w hw
    obtain ⟨m', hm'1, hm'm, hA', hne'⟩ := exists_exact_level_low
      (lowersHt_one_of_neg hV'neg) m hnot
    have hG := ih m' hm'm (xUnit τ K j w * V * xUnit τ K j (-w)) hV'neg hA' hne' hm'1
    refine Goal.conj (kk := xUnit τ K j w) (xUnit_mem_adjointGroup j _) ?_
    have : xUnit τ K j w * (V * 1 * 1) * (xUnit τ K j w)⁻¹ =
        (xUnit τ K j w * V * xUnit τ K j (-w)) * 1 * 1 := by rw [hinv]; group
    rw [this]; exact hG

theorem base_case (hU : UnitStr τ K) [Finite K] (hq : H2q τ < Nat.card K)
    (g : adjointGroup τ K) (hg : g ∉ Subgroup.center (adjointGroup τ K))
    (hΔ : bigCellDet (natMat τ K (g.1 : Module.End K (RootModule τ K))) ≠ 0) :
    ∃ (kk : adjointGroup τ K) (i : Fin τ.rank),
      GoodAt ((kk * g * kk⁻¹ : adjointGroup τ K).1 : ModGL τ K) {i} := by
  classical
  obtain ⟨t, ht, cm, cp, hz⟩ := cell_decomp_torus g.2 hΔ
  have hq3 : 3 < Nat.card K := by
    have : 3 ≤ H2q τ := three_le_H2q τ
    omega
  have hVn : (nLong K)⁻¹ * uProd K cm * nLong K ∈ negUnipotent τ K :=
    conj_mem_negUnipotent (uProd_mem_posUnipotent cm)
  have hUp : uProd K cp ∈ posUnipotent τ K := uProd_mem_posUnipotent cp
  set V := (nLong K)⁻¹ * uProd K cm * nLong K with hVdef
  set U := uProd K cp with hUdef
  suffices hG : Goal (g.1 : ModGL τ K) by
    obtain ⟨kk, hkk, i, hgood⟩ := hG
    exact ⟨⟨kk, hkk⟩, i, hgood⟩
  by_contra hGoal
  have hdeg : ∀ j : Fin τ.rank, Coord τ K j U 0 ∧ V ∈ NegRad τ K j ∧
      ∀ x, t⁻¹ * xUnit τ K j x * t⁻¹⁻¹ = xUnit τ K j x := by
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
  have hU0 : ∀ j, Coord τ K j U 0 := fun j => (hdeg j).1
  have hV0 : ∀ j, V ∈ NegRad τ K j := fun j => (hdeg j).2.1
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
      exact raiseV_goal hU hq m V hVn hA hne hm1
  · obtain ⟨n, hn⟩ := exists_not_raises hU1
    obtain ⟨m, hm1, -, hA, hne⟩ := exists_exact_level (raisesHt_one_of_pos hUp) n hn
    apply hGoal
    rw [hz]
    exact lowerU_goal hU hq m V U hVn hUp hA hne hm1

end CFSG.LeanEval.Ore.Chev
