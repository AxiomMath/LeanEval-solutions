module

public import LeanEval.Ore.Lie.PSU.RankGauss.Frame

/-!
# SU_n rank induction: eigenvectors

Eigenvector/eigenpair lemmas for the hermitian form (`eig_pair`, `hf_three`), culminating in `isScalar_of_isotropic_eigen`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] (σ : K →+* K) {n : ℕ}

/-- standard basis vector -/
@[expose] def ev (a : Fin n) : Fin n → K := Pi.single a 1

theorem hf_ev (a c : Fin n) : hf σ (ev a : Fin n → K) (ev c) = if c = Fin.rev a then 1 else 0 := by
  classical
  rw [ev, hf_single_left, ev]
  simp [Pi.single_apply, eq_comm]

theorem ev_apply (a c : Fin n) : (ev a : Fin n → K) c = if c = a then 1 else 0 := by
  classical
  simp [ev, Pi.single_apply]

theorem eig_pair (M : Matrix (Fin n) (Fin n) K) {a c : Fin n} (hac : a ≠ c) {x y α γ μ : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (ha : M *ᵥ ev a = α • ev a) (hc : M *ᵥ ev c = γ • ev c)
    (hμ : M *ᵥ (x • ev a + y • ev c) = μ • (x • ev a + y • ev c)) : α = γ := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ha, hc] at hμ
  have h1 := congrFun hμ a
  have h2 := congrFun hμ c
  simp [ev_apply, hac, hac.symm] at h1 h2
  have e1 : α = μ := mul_left_cancel₀ hx (by linear_combination h1)
  have e2 : γ = μ := mul_left_cancel₀ hy (by linear_combination h2)
  rw [e1, e2]

theorem eq_rev_i0 (hn : 3 ≤ n) (j : Fin n) : i0 hn = Fin.rev j ↔ j = iL hn := by
  constructor
  · intro h; rw [← Fin.rev_rev j, ← h, rev_i0]
  · rintro rfl; rw [rev_iL]

theorem eq_rev_iL (hn : 3 ≤ n) (j : Fin n) : iL hn = Fin.rev j ↔ j = i0 hn := by
  constructor
  · intro h; rw [← Fin.rev_rev j, ← h, rev_iL]
  · rintro rfl; rw [rev_i0]

theorem hf_three (hn : 3 ≤ n) {j : Fin n} (hj : j = Fin.rev j) (hj0 : j ≠ i0 hn) (hjL : j ≠ iL hn)
    (a b : K) :
    hf σ (ev j + a • ev (i0 hn) + b • ev (iL hn) : Fin n → K)
      (ev j + a • ev (i0 hn) + b • ev (iL hn)) = 1 + σ a * b + σ b * a := by
  have hne := i0_ne_iL hn
  have h1 : i0 hn ≠ j := hj0.symm
  have h2 : iL hn ≠ j := hjL.symm
  simp only [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, hf_ev, rev_i0, rev_iL]
  rw [← hj]
  simp [hne, hne.symm, h1, h2, hj0, hjL, eq_rev_i0 hn, eq_rev_iL hn]
  ring

theorem isScalar_of_isotropic_eigen (hσσ : ∀ x, σ (σ x) = x) (hn : 3 ≤ n) {k : K} (hk0 : k ≠ 0) (hk : k + σ k = 0)
    (htr : ∀ s : K, σ s = s → ∃ b, b + σ b = s) {a2 : K} (ha0 : a2 ≠ 0) (ha1 : a2 ≠ 1)
    {g : GL (Fin n) K}
    (h : ∀ t : Fin n → K, hf σ t t = 0 → ∃ l : K, (g : Matrix (Fin n) (Fin n) K) *ᵥ t = l • t) :
    IsScalar g := by
  classical
  set M : Matrix (Fin n) (Fin n) K := (g : Matrix (Fin n) (Fin n) K) with hM
  have hne := i0_ne_iL hn
  have iso_ev : ∀ j : Fin n, j ≠ Fin.rev j → hf σ (ev j : Fin n → K) (ev j) = 0 := by
    intro j hj; rw [hf_ev, if_neg hj]
  obtain ⟨l0, h0⟩ := h (ev (i0 hn)) (iso_ev _ (by rw [rev_i0]; exact hne))
  have hL0 : M *ᵥ (ev (iL hn) : Fin n → K) = l0 • ev (iL hn) := by
    obtain ⟨lL, hL⟩ := h (ev (iL hn)) (iso_ev _ (by rw [rev_iL]; exact hne.symm))
    obtain ⟨μ, hμ⟩ := h ((1 : K) • ev (i0 hn) + k • ev (iL hn)) (by
      simp only [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, hf_ev, rev_i0, rev_iL]
      simp [hne, hne.symm]
      linear_combination hk)
    have := eig_pair M hne one_ne_zero hk0 h0 hL hμ
    rw [hL, ← this]
  have hall : ∀ j, M *ᵥ (ev j : Fin n → K) = l0 • ev j := by
    intro j
    by_cases hj0 : j = i0 hn
    · subst hj0; exact h0
    by_cases hjL : j = iL hn
    · subst hjL; exact hL0
    by_cases hmid : j = Fin.rev j
    · obtain ⟨w1, hw1⟩ := htr (-1) (by simp)
      have coord : ∀ (a b μ : K),
          M *ᵥ (ev j + a • ev (i0 hn) + b • ev (iL hn) : Fin n → K) =
            μ • (ev j + a • ev (i0 hn) + b • ev (iL hn)) →
          ∀ i, (M *ᵥ (ev j : Fin n → K)) i + a * l0 * ev (i0 hn) i + b * l0 * ev (iL hn) i =
            μ * (ev j i + a * ev (i0 hn) i + b * ev (iL hn) i) := by
        intro a b μ hμ i
        have := congrFun hμ i
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, h0, hL0, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at this
        linear_combination this
      have hσa2 : σ a2 ≠ 0 := by simpa using ha0
      obtain ⟨μ1, hμ1⟩ := h (ev j + (1 : K) • ev (i0 hn) + w1 • ev (iL hn)) (by
        rw [hf_three σ hn hmid hj0 hjL]; simp; linear_combination hw1)
      obtain ⟨μ2, hμ2⟩ := h (ev j + a2 • ev (i0 hn) + (w1 / σ a2) • ev (iL hn)) (by
        rw [hf_three σ hn hmid hj0 hjL, map_div₀, hσσ]
        field_simp
        linear_combination hw1)
      have c1 := coord _ _ _ hμ1
      have c2 := coord _ _ _ hμ2
      have hji0 : (ev (i0 hn) : Fin n → K) j = 0 := by rw [ev_apply, if_neg hj0]
      have hjiL : (ev (iL hn) : Fin n → K) j = 0 := by rw [ev_apply, if_neg hjL]
      have hjj : (ev j : Fin n → K) j = 1 := by rw [ev_apply, if_pos rfl]
      have hi0i0 : (ev (i0 hn) : Fin n → K) (i0 hn) = 1 := by rw [ev_apply, if_pos rfl]
      have hiLi0 : (ev (iL hn) : Fin n → K) (i0 hn) = 0 := by rw [ev_apply, if_neg hne]
      have hjI0 : (ev j : Fin n → K) (i0 hn) = 0 := by rw [ev_apply, if_neg (fun h => hj0 h.symm)]
      have hjIL : (ev j : Fin n → K) (iL hn) = 0 := by rw [ev_apply, if_neg (fun h => hjL h.symm)]
      have hi0iL : (ev (i0 hn) : Fin n → K) (iL hn) = 0 := by rw [ev_apply, if_neg (Ne.symm hne)]
      have hiLiL : (ev (iL hn) : Fin n → K) (iL hn) = 1 := by rw [ev_apply, if_pos rfl]
      have e1 := c1 j
      have e2 := c2 j
      have e3 := c1 (i0 hn)
      have e4 := c2 (i0 hn)
      have e5 := c1 (iL hn)
      rw [hji0, hjiL, hjj] at e1 e2
      rw [hi0i0, hiLi0, hjI0] at e3 e4
      rw [hi0iL, hiLiL, hjIL] at e5
      have hμ : μ1 = l0 := by
        have : (a2 - 1) * (μ1 - l0) = 0 := by
          have hμ12 : μ1 = μ2 := by linear_combination -e1 + e2
          subst hμ12
          linear_combination e3 - e4
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd (sub_eq_zero.1 h') ha1
        · exact sub_eq_zero.1 h'
      funext i
      have c := c1 i
      rw [hμ] at c
      by_cases hi : i = j
      · subst hi
        rw [hji0, hjiL, hjj] at c
        simp [ev_apply]
        linear_combination c
      · by_cases hi0 : i = i0 hn
        · subst hi0
          rw [hi0i0, hiLi0, hjI0] at c
          simp [ev_apply, hi]
          linear_combination c
        · by_cases hiL : i = iL hn
          · subst hiL
            rw [hi0iL, hiLiL, hjIL] at c
            simp [ev_apply, hi]
            linear_combination c
          · rw [ev_apply, ev_apply, ev_apply, if_neg hi0, if_neg hiL, if_neg hi] at c
            simp [ev_apply, hi]
            linear_combination c
    · obtain ⟨γ, hγ⟩ := h (ev j) (iso_ev j hmid)
      obtain ⟨μ, hμ⟩ := h ((1 : K) • ev (i0 hn) + (1 : K) • ev j) (by
        simp only [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, hf_ev, rev_i0]
        simp [hne, hne.symm, hj0, Ne.symm hj0, hjL, hmid, eq_rev_i0 hn, eq_rev_iL hn, Ne.symm hmid])
      have := eig_pair M (Ne.symm hj0) one_ne_zero one_ne_zero h0 hγ hμ
      rw [hγ, ← this]
  refine ⟨l0, ?_⟩
  ext r c
  have := congrFun (hall c) r
  rw [Matrix.mulVec, dotProduct] at this
  simp only [ev_apply, Pi.smul_apply, smul_eq_mul] at this
  simp [Matrix.mul_apply] at this
  simpa [Matrix.smul_apply, Matrix.one_apply, eq_comm] using this

end CFSG.LeanEval.Ore.SUn
