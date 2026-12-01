module

public import LeanEval.Ore.Lie.POmegaMinus.NegBlock.Elements
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Emb

/-!
# `x` has no eigenvalue `ν` with `ν² ≠ 1` (when `-1` is not a square)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {K : Type} [Field K] {b c d : K} {k : ℕ}

theorem noEig_xM (hd : d ≠ 0) (hdd : d * d = 4 * c - b ^ 2) (hnsq : ∀ r : K, r * r ≠ -1)
    (ν : K) (hν : ν * ν ≠ 1) : NoEig (xM k b c d) ν := by
  intro v hv hc
  apply hv
  have hcoord : ∀ i, (xM k b c d *ᵥ v) i = ν * v i := fun i => by
    rw [hc]; simp
  funext i
  rcases i with i | i | j
  · have h := hcoord (.inl i)
    rw [xM_inl] at h
    have hs := sgn_mul_self (K := K) k i
    by_contra hne
    have : sgn k i = ν := mul_right_cancel₀ hne h
    exact hν (by rw [← this]; exact hs)
  · have h := hcoord (.inr (.inl i))
    rw [xM_inr_inl] at h
    have hs := sgn_mul_self (K := K) k i
    by_contra hne
    have : sgn k i = ν := mul_right_cancel₀ hne h
    exact hν (by rw [← this]; exact hs)
  · have h0 := hcoord (.inr (.inr 0))
    have h1 := hcoord (.inr (.inr 1))
    rw [xM_mid0] at h0
    rw [xM_mid1] at h1
    have hn : ν * ν + 1 ≠ 0 := fun h => hnsq ν (by linear_combination h)
    set v0 := v (.inr (.inr 0))
    set v1 := v (.inr (.inr 1))
    have hd2 : d * d ≠ 0 := mul_ne_zero hd hd
    have e0 : (ν * ν + 1) * v0 = 0 := by
      field_simp at h0 h1
      have : (d * d) * ((ν * ν + 1) * v0) = 0 := by
        linear_combination (b - ν * d) * h0 + 2 * c * h1 + ((ν * ν + 1) * v0 - (ν * ν) * v0) * hdd
      exact (mul_eq_zero.1 this).resolve_left hd2
    have e1 : (ν * ν + 1) * v1 = 0 := by
      field_simp at h0 h1
      have : (d * d) * ((ν * ν + 1) * v1) = 0 := by
        linear_combination (-b - ν * d) * h1 - 2 * h0 + ((ν * ν + 1) * v1 - (ν * ν) * v1) * hdd
      exact (mul_eq_zero.1 this).resolve_left hd2
    fin_cases j
    · exact (mul_eq_zero.1 e0).resolve_left hn
    · exact (mul_eq_zero.1 e1).resolve_left hn

end CFSG.LeanEval.Ore.OmegaMinus
