module

public import LeanEval.Ore.Lie.F4.GaussH2Base
public import LeanEval.Ore.Lie.F4.GaussH2FnPoly

/-!
# H2′ char-free B4 (raise side): `raise_exists_jN`, `raiseV_stepN`, `raiseV_goalN`

No `UnitStr`: the raising step uses the divided powers `En j n` of `x_j(X)`.
`GenEGrp` is the generation statement (`gen_E_grp`), taken as a hypothesis.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

variable {τ : Tag} {K : Type} [Field K]

/-- Generation by the divided powers of `E_j` from the lowest vector (`gen_E_grp`). -/
@[expose] def GenEGrp (τ : Tag) (K : Type) [Field K] : Prop :=
  ∀ A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K,
    (∀ j (n : ℕ), 1 ≤ n → En τ K j n * A = A * En τ K j n) →
    (∀ (hpos : 0 < nLab τ) (a : Fin (nLab τ)), A a ⟨nLab τ - 1, by omega⟩ = 0) → A = 0

theorem raise_exists_jN (hgen : GenEGrp τ K) {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K) (hA : LowersHt m A)
    (hne : ∃ r c, wtF τ c = wtF τ r + m ∧ A r c ≠ 0) :
    ∃ (j : Fin τ.rank) (n : ℕ) (r c : Fin (nLab τ)), 1 ≤ n ∧ wtF τ r + m = wtF τ c + n ∧
      (En τ K j n * A - A * En τ K j n) r c ≠ 0 ∧
      ∀ k, 1 ≤ k → k < n → ∀ r' c', wtF τ r' + m = wtF τ c' + k →
        (En τ K j k * A - A * En τ K j k) r' c' = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  -- first-violation argument: all level commutators vanish
  have hz : ∀ j (n : ℕ), 1 ≤ n → ∀ r c, wtF τ r + m = wtF τ c + n →
      (En τ K j n * A - A * En τ K j n) r c = 0 := by
    intro j n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn r c hrc
      by_contra hne'
      obtain ⟨k, hk1, hkn, r', c', h', hne''⟩ := hcon j n r c hn hrc hne'
      exact hne'' (ih k hkn hk1 r' c' h')
  obtain ⟨r0, c0, hw0, hA0⟩ := hne
  set B : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K :=
    Matrix.of fun a c => if wtF τ c = wtF τ a + m then A a c else 0 with hB
  have hcomm : ∀ j (n : ℕ), 1 ≤ n → En τ K j n * B = B * En τ K j n := by
    intro j n hn
    ext r c
    simp only [Matrix.mul_apply]
    by_cases hrc : wtF τ r + m = wtF τ c + n
    · have h1 := hz j n hn r c hrc
      simp only [Matrix.sub_apply, Matrix.mul_apply, sub_eq_zero] at h1
      calc ∑ s, En τ K j n r s * B s c = ∑ s, En τ K j n r s * A s c := by
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hF : En τ K j n r s = 0
            · simp [hF]
            · have := En_shift hF
              have hB' : B s c = A s c := by simp only [hB, Matrix.of_apply]; rw [if_pos (by omega)]
              rw [hB']
        _ = ∑ s, A r s * En τ K j n s c := h1
        _ = ∑ s, B r s * En τ K j n s c := by
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hF : En τ K j n s c = 0
            · simp [hF]
            · have := En_shift hF
              have hB' : B r s = A r s := by simp only [hB, Matrix.of_apply]; rw [if_pos (by omega)]
              rw [hB']
    · have hz1 : ∀ s ∈ (Finset.univ : Finset (Fin (nLab τ))), En τ K j n r s * B s c = 0 := by
        intro s _
        by_contra hne'
        have h1 : En τ K j n r s ≠ 0 := left_ne_zero_of_mul hne'
        have h2 : B s c ≠ 0 := right_ne_zero_of_mul hne'
        have := En_shift h1
        simp only [hB, Matrix.of_apply] at h2
        split_ifs at h2 with h3
        · omega
        · exact h2 rfl
      have hz2 : ∀ s ∈ (Finset.univ : Finset (Fin (nLab τ))), B r s * En τ K j n s c = 0 := by
        intro s _
        by_contra hne'
        have h1 : En τ K j n s c ≠ 0 := right_ne_zero_of_mul hne'
        have h2 : B r s ≠ 0 := left_ne_zero_of_mul hne'
        have := En_shift h1
        simp only [hB, Matrix.of_apply] at h2
        split_ifs at h2 with h3
        · omega
        · exact h2 rfl
      rw [Finset.sum_eq_zero hz1, Finset.sum_eq_zero hz2]
  have h0 : ∀ (hpos : 0 < nLab τ) (a : Fin (nLab τ)), B a ⟨nLab τ - 1, by omega⟩ = 0 := by
    intro hpos a
    have hb := wtF_bot hpos a
    simp only [hB, Matrix.of_apply]
    split_ifs with h
    · omega
    · rfl
  have hzB := hgen B hcomm h0
  have : B r0 c0 = A r0 c0 := by simp only [hB, Matrix.of_apply]; rw [if_pos hw0]
  rw [hzB] at this
  exact hA0 this.symm

end CFSG.LeanEval.Ore.Chev
