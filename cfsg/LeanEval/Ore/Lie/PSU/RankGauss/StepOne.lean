module

public import LeanEval.Ore.Lie.PSU.RankGauss.Exist

/-!
# S2 (Step 1) of the large-`q` case of `PSU_n(q)`

For a non-scalar `g ∈ SU_n`, some unitary conjugate has bottom-right entry `1`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [Finite K] {q : ℕ} (σ : K →+* K)
  (hσ : ∀ x, σ x = x ^ q) (hσσ : ∀ x, σ (σ x) = x) (hK : Nat.card K = q ^ 2)

include hσ hσσ hK in
/-- **S2 (Step 1).** For `n ≥ 3` and a non-scalar `g ∈ SU_n`, some unitary conjugate of `g`
has bottom-right entry `1`.  (Math: pick an isotropic `t` with `g t ∉ ⟨t⟩` -- exists since a
unitary map fixing all isotropic lines is scalar -- then an isotropic `s` with `h(s,t) = 1` and
`h(s, g t) = 1`: the affine space `{h(s,t)=1, h(s,gt)=1}` has an isotropic point by
trace/norm surjectivity. Complete `(s,t)` to a unitary frame (Witt / orthonormal basis of the
complement, S1) and rescale `(s,t) ↦ (τ s, σ(τ)⁻¹ t)` freely.  Conjugator in `Un`, not `SUn`.) -/
theorem step_one (hq : 3 ≤ q) {n : ℕ} (hn : 3 ≤ n) {g : GL (Fin n) K} (hg : g ∈ SUn σ n)
    (hns : ¬ IsScalar g) :
    ∃ c ∈ Un σ n, ((c * g * c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 1 := by
  classical
  have hne := exists_not_fixed σ hσ hK hq
  obtain ⟨s, t, hss, htt, hst, hsw⟩ := exists_hyp_pair σ hσ hσσ hK hq hn hg.1 hns
  have hne0 := i0_ne_iL hn
  have hiso0 : hf σ (ev (i0 hn) : Fin n → K) (ev (i0 hn)) = 0 := by
    rw [hf_ev, rev_i0, if_neg hne0]
  have hisoL : hf σ (ev (iL hn) : Fin n → K) (ev (iL hn)) = 0 := by
    rw [hf_ev, rev_iL, if_neg hne0.symm]
  have hhyp : hf σ (ev (i0 hn) : Fin n → K) (ev (iL hn)) = 1 := by
    rw [hf_ev, rev_i0, if_pos rfl]
  obtain ⟨c, hc, hcs, hct⟩ := exists_unitary_map σ hσσ hne hn hss htt hst hiso0 hisoL hhyp
  refine ⟨c, hc, ?_⟩
  set C : Matrix (Fin n) (Fin n) K := (c : Matrix (Fin n) (Fin n) K) with hC
  set C' : Matrix (Fin n) (Fin n) K := ((c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) with hC'
  set G : Matrix (Fin n) (Fin n) K := (g : Matrix (Fin n) (Fin n) K) with hG
  have hCC' : C' * C = 1 := by rw [hC, hC', ← Units.val_mul]; simp
  have hc'L : C' *ᵥ (ev (iL hn) : Fin n → K) = t := by
    rw [← hct, Matrix.mulVec_mulVec, hCC', Matrix.one_mulVec]
  have hentry : ((c * g * c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) (iL hn) (iL hn)
      = (C *ᵥ (G *ᵥ t)) (iL hn) := by
    have : ((c * g * c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        C * G * C' := by simp [hC, hG, hC']
    rw [this, ← hc'L]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ev]
    simp [Matrix.mulVec_single_one]
  show ((c * g * c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) (iL hn) (iL hn) = 1
  rw [hentry]
  have h1 : (C *ᵥ (G *ᵥ t)) (iL hn) = hf σ (ev (i0 hn) : Fin n → K) (C *ᵥ (G *ᵥ t)) := by
    rw [ev, hf_single_left, rev_i0, map_one, one_mul]
  rw [h1, ← hcs, hf_Un σ hc, hsw]

end CFSG.LeanEval.Ore.SUn
