module

public import LeanEval.Ore.Lie.PSU.Small2.Q2T.EmbVec
public import LeanEval.Ore.Lie.PSU.Small2.Q2T.Rank1

/-!
# Piece C3: moving an isotropic vector to `e₀` by a unitary map, and conjugating the transvection
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Q2T

open Matrix

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {n : ℕ}

theorem exists_conj_e0 (hσσ : ∀ x, σ (σ x) = x) (hne : ∃ c, σ c ≠ c)
    (hβ : ∃ β, β + σ β = 1) (hn : 3 ≤ n) {u : Fin n → K} (hu0 : u ≠ 0) (huu : hf σ u u = 0) :
    ∃ c ∈ Un σ n, (c : Matrix (Fin n) (Fin n) K) *ᵥ u = ev (i0 hn) := by
  obtain ⟨β, hβ⟩ := hβ
  obtain ⟨s1, hs1⟩ := exists_partner σ hσσ hu0
  have hus1 : hf σ u s1 = 1 := by rw [hf_comm σ hσσ s1 u, hs1, map_one]
  have hH : σ (hf σ s1 s1) = hf σ s1 s1 := (hf_comm σ hσσ s1 s1).symm
  set H := hf σ s1 s1
  set lam : K := -(H * β)
  have htt : hf σ (s1 + lam • u) (s1 + lam • u) = 0 := by
    simp only [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, hs1, hus1, huu]
    have : σ lam = -(H * σ β) := by simp only [lam, map_neg, map_mul, hH]
    rw [this]
    simp only [lam]
    linear_combination (-H) * hβ
  have hut : hf σ u (s1 + lam • u) = 1 := by
    simp only [hf_add_right, hf_smul_right, hus1, huu]; ring
  have hi : hf σ (ev (i0 hn) : Fin n → K) (ev (i0 hn)) = 0 := by
    rw [hf_ev, if_neg]; rw [rev_i0]; exact i0_ne_iL hn
  have hL : hf σ (ev (iL hn) : Fin n → K) (ev (iL hn)) = 0 := by
    rw [hf_ev, if_neg]; rw [rev_iL]; exact (i0_ne_iL hn).symm
  have hiL : hf σ (ev (i0 hn) : Fin n → K) (ev (iL hn)) = 1 := by
    rw [hf_ev, if_pos]; rw [rev_i0]
  obtain ⟨c, hc, hcu, -⟩ := exists_unitary_map σ hσσ hne hn huu htt hut hi hL hiL
  exact ⟨c, hc, hcu⟩

end CFSG.LeanEval.Ore.SUn.Q2T
