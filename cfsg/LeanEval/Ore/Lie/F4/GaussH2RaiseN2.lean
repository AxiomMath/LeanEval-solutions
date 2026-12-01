module

public import LeanEval.Ore.Lie.F4.GaussH2RaiseN

/-!
# H2′ char-free B4 (raise side): the step `raiseV_stepN` and the goal `raiseV_goalN`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

variable {τ : Tag} {K : Type} [Field K]

/-- Coefficient `n` of the conjugation polynomial is the divided-power commutator, provided the
lower commutators vanish at level positions. -/
theorem conj_coeff_eq_comm {m : ℕ} {A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K}
    (j : Fin τ.rank) {n : ℕ} (hn : 1 ≤ n) (r c : Fin (nLab τ))
    (hrc : wtF τ r + m = wtF τ c + n)
    (hmin : ∀ k, 1 ≤ k → k < n → ∀ r' c', wtF τ r' + m = wtF τ c' + k →
      (En τ K j k * A - A * En τ K j k) r' c' = 0) :
    ∑ p ∈ Finset.range (n + 1), (-1 : K) ^ (n - p) * (En τ K j p * A * En τ K j (n - p)) r c =
      (En τ K j n * A - A * En τ K j n) r c := by
  classical
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  -- middle terms
  have hmid : ∀ p, 1 ≤ p → p < n' + 1 →
      (En τ K j p * A * En τ K j (n' + 1 - p)) r c = (A * (En τ K j p * En τ K j (n' + 1 - p))) r c := by
    intro p hp1 hp2
    rw [Matrix.mul_apply, ← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hE : En τ K j (n' + 1 - p) t c = 0
    · simp [hE]
    · have hsh := En_shift hE
      have h1 := hmin p hp1 hp2 r t (by omega)
      simp only [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1]
  have hsum := En_alt_sum (K := K) j (k := n' + 1) (by omega)
  have hsumM := congrArg (fun M => (A * M) r c) hsum
  simp only [Matrix.mul_zero, Matrix.zero_apply, Matrix.mul_sum, Matrix.sum_apply] at hsumM
  simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] at hsumM
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hsumM ⊢
  have hmidsum : ∑ i ∈ Finset.range n', (-1 : K) ^ (n' + 1 - (i + 1)) *
      (En τ K j (i + 1) * A * En τ K j (n' + 1 - (i + 1))) r c =
      ∑ i ∈ Finset.range n', (-1 : K) ^ (n' + 1 - (i + 1)) *
        (A * (En τ K j (i + 1) * En τ K j (n' + 1 - (i + 1)))) r c :=
    Finset.sum_congr rfl fun i hi => by
      rw [hmid (i + 1) (by omega) (by have := Finset.mem_range.1 hi; omega)]
  rw [hmidsum]
  simp only [En_zero, Matrix.one_mul, Matrix.mul_one, Nat.sub_zero, Nat.sub_self, pow_zero,
    one_mul, Nat.zero_add] at hsumM ⊢
  simp only [Matrix.sub_apply]
  linear_combination hsumM

theorem raiseV_stepN (hgen : GenEGrp τ K) {m : ℕ} (hm : 2 ≤ m) {V : ModGL τ K}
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
  obtain ⟨j, n, r, c, hn, hsh, hcomm, hmin⟩ := raise_exists_jN hgen (by omega) A hA hent
  obtain ⟨R, hRd, hRev, hRc⟩ := x_conj_matrix_poly' (K := K) j A r c
  have hRn : R.coeff n ≠ 0 := by
    rw [hRc n, conj_coeff_eq_comm j hn r c hsh hmin]
    exact hcomm
  have hRne : R ≠ 0 := fun h0 => hRn (by rw [h0, coeff_zero])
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

theorem raiseV_goalN (hgen : GenEGrp τ K) [Finite K] (hq : H2q τ < Nat.card K) :
    ∀ (m : ℕ) (V : ModGL τ K), V ∈ negUnipotent τ K →
      LowersHt m (natMat τ K (V : Module.End K (RootModule τ K)) - 1) →
      ¬ LowersHt (m + 1) (natMat τ K (V : Module.End K (RootModule τ K)) - 1) → 1 ≤ m →
      Goal (V * 1 * 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V hV hA hne hm
  by_cases hnd : ∃ j : Fin τ.rank, ∃ c : K, ∃ n ∈ NegRad τ K j, V = yUnit τ K j c * n ∧ c ≠ 0
  · obtain ⟨j, c, n, hn, hVd, hc⟩ := hnd
    have hq3 : 3 < Nat.card K := by
      have : 3 ≤ H2q τ := three_le_H2q τ
      omega
    have hC : Coord τ K j (1 : ModGL τ K) 0 := ⟨1, one_mem _, by simp [xUnit_zero]⟩
    obtain ⟨kk, hkk, hgood⟩ := fix_nondegenerate hq3 j (T := 1) (U := 1) (one_mem _) hn hVd hC 1
      (fun x => by simp) (by simpa using hc)
    exact ⟨kk, hkk, j, hgood⟩
  · push Not at hnd
    have hall : ∀ j : Fin τ.rank, V ∈ NegRad τ K j := by
      intro j
      obtain ⟨c, n, hn, hVd⟩ := negUnipotent_decomp j hV
      have hc : c = 0 := hnd j c n hn hVd
      rw [hVd, hc, yUnit_zero, one_mul]; exact hn
    have h2 := lowersHt_two_of_negRad hV hall
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have : m = 1 := by omega
      subst this
      exact hne h2
    obtain ⟨j, B, hBc, hB⟩ := raiseV_stepN hgen hm2 hA hne
    have hrk : 1 ≤ τ.rank := by have := τ.rank_pos; omega
    have hlt : B.card < Nat.card K := by
      have h3 : 2 * polySupX τ ≤ 2 * τ.rank * max (polySup τ) (polySupX τ) := by
        have h1 : polySupX τ ≤ max (polySup τ) (polySupX τ) := le_max_right _ _
        calc 2 * polySupX τ ≤ 2 * 1 * max (polySup τ) (polySupX τ) := by omega
          _ ≤ 2 * τ.rank * max (polySup τ) (polySupX τ) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrk)
      have := two_polySup_le_H2q τ
      have := two_polySupX_le_H2q τ
      omega
    obtain ⟨w, hw⟩ := exists_notMem_finset' B hlt
    have hinv : (xUnit τ K j w)⁻¹ = xUnit τ K j (-w) := by rw [← xUnit_neg]
    have hV'n : xUnit τ K j w * V * xUnit τ K j (-w) ∈ NegRad τ K j := by
      have := conj_mem_NegRad (xUnit_mem_levi j w) (hall j)
      rwa [hinv] at this
    have hV'neg := NegRad_le_neg j hV'n
    have hnot := hB w hw
    obtain ⟨m', hm'1, hm'm, hA', hne'⟩ := exists_exact_level_low
      (lowersHt_one_of_neg hV'neg) m hnot
    have hG := ih m' hm'm (xUnit τ K j w * V * xUnit τ K j (-w)) hV'neg hA' hne' hm'1
    refine Goal.conj (kk := xUnit τ K j w) (xUnit_mem_adjointGroup j _) ?_
    have : xUnit τ K j w * (V * 1 * 1) * (xUnit τ K j w)⁻¹ =
        (xUnit τ K j w * V * (xUnit τ K j w)⁻¹) * 1 * 1 := by group
    rw [this, hinv]; exact hG

end CFSG.LeanEval.Ore.Chev
