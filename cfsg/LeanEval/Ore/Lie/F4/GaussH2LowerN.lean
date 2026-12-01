module

public import LeanEval.Ore.Lie.F4.GaussH2Base
public import LeanEval.Ore.Lie.F4.GaussH2GenGrp
public import LeanEval.Ore.Lie.F4.GaussH2FnPoly

/-!
# H2′ char-free B3/B4 (lower side): `lower_exists_jN`, `lowerU_stepN`, `lowerU_goalN` (no `UnitStr`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  Polynomial

variable {τ : Tag} {K : Type} [Field K]

theorem lower_exists_jN {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K) (hA : RaisesHt m A)
    (hne : ∃ r c, wtF τ r = wtF τ c + m ∧ A r c ≠ 0) :
    ∃ (j : Fin τ.rank) (n : ℕ) (r c : Fin (nLab τ)), 1 ≤ n ∧ wtF τ r + n = wtF τ c + m ∧
      (A * Fn τ K j n - Fn τ K j n * A) r c ≠ 0 ∧
      ∀ k, 1 ≤ k → k < n → ∀ r' c', wtF τ r' + k = wtF τ c' + m →
        (A * Fn τ K j k - Fn τ K j k * A) r' c' = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  -- first-violation argument: all level commutators vanish
  have hz : ∀ j (n : ℕ), 1 ≤ n → ∀ r c, wtF τ r + n = wtF τ c + m →
      (A * Fn τ K j n - Fn τ K j n * A) r c = 0 := by
    intro j n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn r c hrc
      by_contra hne'
      obtain ⟨k, hk1, hkn, r', c', h', hne''⟩ := hcon j n r c hn hrc hne'
      exact hne'' (ih k hkn hk1 r' c' h')
  obtain ⟨r0, c0, hw0, hA0⟩ := hne
  set B : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K :=
    Matrix.of fun a c => if wtF τ a = wtF τ c + m then A a c else 0 with hB
  have hcomm : ∀ j (n : ℕ), 1 ≤ n → Fn τ K j n * B = B * Fn τ K j n := by
    intro j n hn
    ext r c
    simp only [Matrix.mul_apply]
    by_cases hrc : wtF τ r + n = wtF τ c + m
    · have h1 := hz j n hn r c hrc
      simp only [Matrix.sub_apply, Matrix.mul_apply, sub_eq_zero] at h1
      calc ∑ s, Fn τ K j n r s * B s c = ∑ s, Fn τ K j n r s * A s c := by
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hF : Fn τ K j n r s = 0
            · simp [hF]
            · have := Fn_shift hF
              have hB' : B s c = A s c := by simp only [hB, Matrix.of_apply]; rw [if_pos (by omega)]
              rw [hB']
        _ = ∑ s, A r s * Fn τ K j n s c := h1.symm
        _ = ∑ s, B r s * Fn τ K j n s c := by
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hF : Fn τ K j n s c = 0
            · simp [hF]
            · have := Fn_shift hF
              have hB' : B r s = A r s := by simp only [hB, Matrix.of_apply]; rw [if_pos (by omega)]
              rw [hB']
    · have hz1 : ∀ s ∈ (Finset.univ : Finset (Fin (nLab τ))), Fn τ K j n r s * B s c = 0 := by
        intro s _
        by_contra hne'
        have h1 : Fn τ K j n r s ≠ 0 := left_ne_zero_of_mul hne'
        have h2 : B s c ≠ 0 := right_ne_zero_of_mul hne'
        have := Fn_shift h1
        simp only [hB, Matrix.of_apply] at h2
        split_ifs at h2 with h3
        · omega
        · exact h2 rfl
      have hz2 : ∀ s ∈ (Finset.univ : Finset (Fin (nLab τ))), B r s * Fn τ K j n s c = 0 := by
        intro s _
        by_contra hne'
        have h1 : Fn τ K j n s c ≠ 0 := right_ne_zero_of_mul hne'
        have h2 : B r s ≠ 0 := left_ne_zero_of_mul hne'
        have := Fn_shift h1
        simp only [hB, Matrix.of_apply] at h2
        split_ifs at h2 with h3
        · omega
        · exact h2 rfl
      rw [Finset.sum_eq_zero hz1, Finset.sum_eq_zero hz2]
  have h0 : ∀ (hpos : 0 < nLab τ) (a : Fin (nLab τ)), B a ⟨0, hpos⟩ = 0 := by
    intro hpos a
    have hb := wtF_top hpos a
    simp only [hB, Matrix.of_apply]
    split_ifs with h
    · omega
    · rfl
  have hzB := gen_F_grp B hcomm h0
  have : B r0 c0 = A r0 c0 := by simp only [hB, Matrix.of_apply]; rw [if_pos hw0]
  rw [hzB] at this
  exact hA0 this.symm


/-- Coefficient `n` of the conjugation polynomial is `(-1)^n` times the divided-power commutator,
provided the lower commutators vanish at level positions. -/
theorem conj_coeff_eq_comm_y {m : ℕ} {A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K}
    (j : Fin τ.rank) {n : ℕ} (hn : 1 ≤ n) (r c : Fin (nLab τ))
    (hrc : wtF τ r + n = wtF τ c + m)
    (hmin : ∀ k, 1 ≤ k → k < n → ∀ r' c', wtF τ r' + k = wtF τ c' + m →
      (A * Fn τ K j k - Fn τ K j k * A) r' c' = 0) :
    ∑ p ∈ Finset.range (n + 1), (-1 : K) ^ p * (Fn τ K j p * A * Fn τ K j (n - p)) r c =
      (-1) ^ n * (Fn τ K j n * A - A * Fn τ K j n) r c := by
  classical
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hmid : ∀ p, 1 ≤ p → p < n' + 1 →
      (Fn τ K j p * A * Fn τ K j (n' + 1 - p)) r c =
        (A * (Fn τ K j p * Fn τ K j (n' + 1 - p))) r c := by
    intro p hp1 hp2
    rw [Matrix.mul_apply, ← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hE : Fn τ K j (n' + 1 - p) t c = 0
    · simp [hE]
    · have hsh := Fn_shift hE
      have h1 := hmin p hp1 hp2 r t (by omega)
      simp only [Matrix.sub_apply, sub_eq_zero] at h1
      rw [← h1]
  have hsum := Fn_alt_sum (K := K) j (k := n' + 1) (by omega)
  have hsumM := congrArg (fun M => (A * M) r c) hsum
  simp only [Matrix.mul_zero, Matrix.zero_apply, Matrix.mul_sum, Matrix.sum_apply] at hsumM
  simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] at hsumM
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hsumM ⊢
  have hmidsum : ∑ i ∈ Finset.range n', (-1 : K) ^ (i + 1) *
      (Fn τ K j (i + 1) * A * Fn τ K j (n' + 1 - (i + 1))) r c =
      ∑ i ∈ Finset.range n', (-1 : K) ^ (i + 1) *
        (A * (Fn τ K j (i + 1) * Fn τ K j (n' + 1 - (i + 1)))) r c :=
    Finset.sum_congr rfl fun i hi => by
      rw [hmid (i + 1) (by omega) (by have := Finset.mem_range.1 hi; omega)]
  rw [hmidsum]
  simp only [Fn_zero, Matrix.one_mul, Matrix.mul_one, Nat.sub_zero, Nat.sub_self, pow_zero,
    one_mul, Nat.zero_add] at hsumM ⊢
  simp only [Matrix.sub_apply]
  linear_combination hsumM


theorem lowerU_stepN {m : ℕ} (hm : 2 ≤ m) {U : ModGL τ K}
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
  obtain ⟨j, n, r, c, hn, hsh, hcomm, hmin⟩ := lower_exists_jN (by omega) A hA hent
  obtain ⟨R, hRd, hRev, hRc⟩ := y_conj_matrix_poly' (K := K) j A r c
  have hRn : R.coeff n ≠ 0 := by
    rw [hRc n, conj_coeff_eq_comm_y j hn r c hsh hmin]
    intro h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    · apply hcomm
      simp only [Matrix.sub_apply] at h ⊢
      linear_combination -h
  have hRne : R ≠ 0 := fun h0 => hRn (by rw [h0, coeff_zero])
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

theorem lowerU_goalN [Finite K] (hq : H2q τ < Nat.card K) :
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
    obtain ⟨j, B, hBc, hB⟩ := lowerU_stepN hm2 hA hne
    have hrk : 1 ≤ τ.rank := by have := τ.rank_pos; omega
    have hlt : B.card < Nat.card K := by
      have h1 : polySup τ ≤ max (polySup τ) (polySupX τ) := le_max_left _ _
      have h3 : 2 * polySup τ ≤ 2 * τ.rank * max (polySup τ) (polySupX τ) := by
        calc 2 * polySup τ ≤ 2 * 1 * max (polySup τ) (polySupX τ) := by omega
          _ ≤ 2 * τ.rank * max (polySup τ) (polySupX τ) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrk)
      have := two_polySup_le_H2q τ
      have := two_polySupX_le_H2q τ
      omega
    obtain ⟨c, n, hn, hVd⟩ := negUnipotent_decomp j hV
    by_cases hc : c = 0
    · obtain ⟨w, hw⟩ := exists_notMem_finset' B hlt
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

end CFSG.LeanEval.Ore.Chev
