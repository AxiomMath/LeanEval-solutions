module

public import LeanEval.Ore.Lie.PSU.RankGauss.Perp

/-!
# SU_n rank induction: index frame

Part of the Gauss-decomposition proof that every element of `SU_n(q)` is a commutator up to scalars (see `PSU.RankGaussCore`).  Main declarations: `i0`, `iL`, `frameVec`, `midIdx`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] (σ : K →+* K) {n : ℕ}

/-- first index -/
@[expose] def i0 (hn : 3 ≤ n) : Fin n := ⟨0, by omega⟩
/-- last index -/
@[expose] def iL (hn : 3 ≤ n) : Fin n := ⟨n - 1, by omega⟩

theorem i0_ne_iL (hn : 3 ≤ n) : i0 hn ≠ iL hn := by
  intro h; have := congrArg Fin.val h; simp [i0, iL] at this; omega

theorem rev_i0 (hn : 3 ≤ n) : Fin.rev (i0 hn) = iL hn := by
  apply Fin.ext; simp [i0, iL, Fin.val_rev]

theorem rev_iL (hn : 3 ≤ n) : Fin.rev (iL hn) = i0 hn := by
  rw [← rev_i0 hn, Fin.rev_rev]

/-- the frame vector attached to index `i` -/
@[expose] def frameVec (hn : 3 ≤ n) (s t : Fin n → K) (u : Fin (n - 2) → (Fin n → K)) (i : Fin n) :
    Fin n → K :=
  if i = i0 hn then s else if i = iL hn then t else
    if h : 0 < i.val ∧ i.val < n - 1 then u ⟨i.val - 1, by omega⟩ else 0

/-- the Gram matrix of a hyperbolic frame -/
@[expose] def Gm (hn : 3 ≤ n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = Equiv.swap (i0 hn) (iL hn) j then 1 else 0

theorem Gm_mul_self (hn : 3 ≤ n) : Gm (K := K) hn * Gm hn = 1 := by
  classical
  ext i j
  simp only [Gm, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap (i0 hn) (iL hn) j)]
  · by_cases h : i = j
    · subst h; simp
    · simp [h]
  · intro k _ hk
    simp [hk]
  · simp

theorem ne_i0_val {hn : 3 ≤ n} {i : Fin n} (h : i ≠ i0 hn) : i.val ≠ 0 := by
  intro h'; apply h; apply Fin.ext; simpa [i0] using h'

theorem ne_iL_val {hn : 3 ≤ n} {i : Fin n} (h : i ≠ iL hn) : i.val ≠ n - 1 := by
  intro h'; apply h; apply Fin.ext; simpa [iL] using h'

/-- the index in the complement -/
@[expose] def midIdx {hn : 3 ≤ n} (i : Fin n) (h0 : i ≠ i0 hn) (hL : i ≠ iL hn) : Fin (n - 2) :=
  ⟨i.val - 1, by have := ne_i0_val h0; have := ne_iL_val hL; have := i.2; omega⟩

theorem midIdx_inj {hn : 3 ≤ n} {i j : Fin n} (hi0 : i ≠ i0 hn) (hiL : i ≠ iL hn)
    (hj0 : j ≠ i0 hn) (hjL : j ≠ iL hn) (h : midIdx i hi0 hiL = midIdx j hj0 hjL) : i = j := by
  have := congrArg Fin.val h
  simp only [midIdx] at this
  have := ne_i0_val hi0; have := ne_i0_val hj0
  apply Fin.ext; omega

variable {s t : Fin n → K} {u : Fin (n - 2) → (Fin n → K)}

theorem frameVec_i0 (hn : 3 ≤ n) : frameVec hn s t u (i0 hn) = s := by
  simp [frameVec]

theorem frameVec_iL (hn : 3 ≤ n) : frameVec hn s t u (iL hn) = t := by
  simp [frameVec, (i0_ne_iL hn).symm]

theorem frameVec_mid {hn : 3 ≤ n} {i : Fin n} (h0 : i ≠ i0 hn) (hL : i ≠ iL hn) :
    frameVec hn s t u i = u (midIdx i h0 hL) := by
  have h1 := ne_i0_val h0; have h2 := ne_iL_val hL; have h3 := i.2
  simp only [frameVec, if_neg h0, if_neg hL]
  rw [dif_pos (by omega)]
  rfl

section
variable (hσσ : ∀ x, σ (σ x) = x) (hss : hf σ s s = 0) (htt : hf σ t t = 0)
  (hst : hf σ s t = 1) (hn : 3 ≤ n)
  (hu1 : ∀ k, hf σ s (u k) = 0 ∧ hf σ t (u k) = 0)
  (hu2 : ∀ k l, hf σ (u k) (u l) = if k = l then 1 else 0)

include hσσ hss htt hst hu1 hu2 in
theorem frame_gram (i j : Fin n) :
    hf σ (frameVec hn s t u i) (frameVec hn s t u j) = Gm hn i j := by
  classical
  have hts := hf_ts_eq σ hσσ hst
  have hus : ∀ k, hf σ (u k) s = 0 := fun k => by rw [hf_comm σ hσσ s, (hu1 k).1, map_zero]
  have hut : ∀ k, hf σ (u k) t = 0 := fun k => by rw [hf_comm σ hσσ t, (hu1 k).2, map_zero]
  have hne := i0_ne_iL hn
  by_cases hi0 : i = i0 hn
  · subst hi0
    by_cases hj0 : j = i0 hn
    · subst hj0; simp [frameVec_i0, hss, Gm, hne]
    by_cases hjL : j = iL hn
    · subst hjL; simp [frameVec_i0, frameVec_iL, hst, Gm]
    · rw [frameVec_i0, frameVec_mid hj0 hjL, (hu1 _).1]
      simp [Gm, Equiv.swap_apply_of_ne_of_ne hj0 hjL, Ne.symm hj0]
  by_cases hiL : i = iL hn
  · subst hiL
    by_cases hj0 : j = i0 hn
    · subst hj0; simp [frameVec_i0, frameVec_iL, hts, Gm]
    by_cases hjL : j = iL hn
    · subst hjL; simp [frameVec_iL, htt, Gm, hne, hne.symm]
    · rw [frameVec_iL, frameVec_mid hj0 hjL, (hu1 _).2]
      simp [Gm, Equiv.swap_apply_of_ne_of_ne hj0 hjL, Ne.symm hjL]
  · by_cases hj0 : j = i0 hn
    · subst hj0
      rw [frameVec_i0, frameVec_mid hi0 hiL, hus]
      simp [Gm, hi0, hiL]
    by_cases hjL : j = iL hn
    · subst hjL
      rw [frameVec_iL, frameVec_mid hi0 hiL, hut]
      simp [Gm, hiL, hi0]
    · rw [frameVec_mid hi0 hiL, frameVec_mid hj0 hjL, hu2]
      simp only [Gm, Matrix.of_apply, Equiv.swap_apply_of_ne_of_ne hj0 hjL]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg, if_neg hij]
        intro h; exact hij (midIdx_inj hi0 hiL hj0 hjL h)

end

theorem frame_mulVec_single (hn : 3 ≤ n) (s t : Fin n → K) (u : Fin (n - 2) → (Fin n → K))
    (i : Fin n) :
    (Matrix.of fun r j => frameVec hn s t u j r : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i 1
      = frameVec hn s t u i := by
  classical
  funext r
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

section
variable [Finite K] (hσσ : ∀ x, σ (σ x) = x) (hne : ∃ c, σ c ≠ c) (hn : 3 ≤ n)
  {s t : Fin n → K} (hss : hf σ s s = 0) (htt : hf σ t t = 0) (hst : hf σ s t = 1)

include hσσ hne hn hss htt hst in
theorem exists_frame :
    ∃ B : Matrix (Fin n) (Fin n) K, B *ᵥ Pi.single (i0 hn) 1 = s ∧
      B *ᵥ Pi.single (iL hn) 1 = t ∧ adjN σ B * Jn n * B = Gm hn := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨u, hu1, hu2⟩ := exists_perp_orthonormal σ hσσ hss htt hst hne
  refine ⟨Matrix.of fun r j => frameVec hn s t u j r, ?_, ?_, ?_⟩
  · rw [frame_mulVec_single, frameVec_i0]
  · rw [frame_mulVec_single, frameVec_iL]
  · ext i j
    rw [← hf_col, frame_mulVec_single, frame_mulVec_single]
    exact frame_gram σ hσσ hss htt hst hn hu1 hu2 i j

include hσσ hne hn hss htt hst in
theorem exists_unitary_map {s' t' : Fin n → K} (hss' : hf σ s' s' = 0) (htt' : hf σ t' t' = 0)
    (hst' : hf σ s' t' = 1) :
    ∃ c ∈ Un σ n, (c : Matrix (Fin n) (Fin n) K) *ᵥ s = s' ∧ (c : Matrix (Fin n) (Fin n) K) *ᵥ t = t' := by
  obtain ⟨B, hB1, hB2, hBG⟩ := exists_frame σ hσσ hne hn hss htt hst
  obtain ⟨B', hB1', hB2', hBG'⟩ := exists_frame σ hσσ hne hn hss' htt' hst'
  have hG : (Gm hn : Matrix (Fin n) (Fin n) K).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det (Gm_mul_self (K := K) hn)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hdet : ∀ B : Matrix (Fin n) (Fin n) K, adjN σ B * Jn n * B = Gm hn → B.det ≠ 0 := by
    intro B hB h0
    apply hG
    rw [← hB, Matrix.det_mul, h0, mul_zero]
  let Bg := Matrix.GeneralLinearGroup.mkOfDetNeZero B (hdet B hBG)
  let Bg' := Matrix.GeneralLinearGroup.mkOfDetNeZero B' (hdet B' hBG')
  have hBg : (Bg : Matrix (Fin n) (Fin n) K) = B := rfl
  have hBg' : (Bg' : Matrix (Fin n) (Fin n) K) = B' := rfl
  have hBX : (Bg : Matrix (Fin n) (Fin n) K) * ((Bg⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Units.val_mul]; simp
  have hXB : ((Bg⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (Bg : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Units.val_mul]; simp
  rw [hBg] at hBX hXB
  refine ⟨Bg' * Bg⁻¹, ?_, ?_, ?_⟩
  · show adjN σ ((Bg' * Bg⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Jn n *
      ((Bg' * Bg⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = Jn n
    rw [Units.val_mul, hBg']
    set X := ((Bg⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    calc adjN σ (B' * X) * Jn n * (B' * X) = adjN σ X * (adjN σ B' * Jn n * B') * X := by
          rw [adjN_mul]; simp only [Matrix.mul_assoc]
      _ = adjN σ X * (adjN σ B * Jn n * B) * X := by rw [hBG', hBG]
      _ = adjN σ (B * X) * Jn n * (B * X) := by rw [adjN_mul]; simp only [Matrix.mul_assoc]
      _ = Jn n := by rw [hBX, adjN_one]; simp
  · rw [Units.val_mul, hBg', ← hB1, Matrix.mulVec_mulVec,
      Matrix.mul_assoc B', hXB, Matrix.mul_one, hB1']
  · rw [Units.val_mul, hBg', ← hB2, Matrix.mulVec_mulVec,
      Matrix.mul_assoc B', hXB, Matrix.mul_one, hB2']

end

end CFSG.LeanEval.Ore.SUn
