module

public import LeanEval.Ore.Lie.GLNielsen.RegNil

/-!
# Krylov vectors of a regular strictly upper triangular matrix
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {n : ℕ} [NeZero n]

/-- the last index -/
@[expose] def lastIdx (n : ℕ) [NeZero n] : Fin n := ⟨n - 1, by have := NeZero.pos n; omega⟩

/-- the last basis vector -/
@[expose] def evec (K : Type*) [Field K] (n : ℕ) [NeZero n] : Fin n → K := Pi.single (lastIdx n) 1

/-- Krylov vectors `N^t e_{n-1}` -/
@[expose] def kap (N : Matrix (Fin n) (Fin n) K) (t : ℕ) : Fin n → K := (N ^ t) *ᵥ evec K n

variable {N : Matrix (Fin n) (Fin n) K}

theorem kap_succ (N : Matrix (Fin n) (Fin n) K) (t : ℕ) : kap N (t + 1) = N *ᵥ kap N t := by
  unfold kap; rw [pow_succ', ← Matrix.mulVec_mulVec]

theorem kap_zero (N : Matrix (Fin n) (Fin n) K) : kap N 0 = evec K n := by
  unfold kap; simp

theorem kap_supp (hN : RegUp N) : ∀ t, Supp (n - 1 - t) (kap N t) := by
  intro t
  induction t with
  | zero =>
    rw [kap_zero]
    intro i hi
    have := i.2
    omega
  | succ t ih =>
    rw [kap_succ]
    by_cases h : n - 1 - t = 0
    · have : N *ᵥ kap N t = 0 := hN.mulVec_eq_zero (by rw [h] at ih; exact ih)
      rw [this]; intro i _; rfl
    · have : n - 1 - t = (n - 1 - (t + 1)) + 1 := by omega
      rw [this] at ih
      exact hN.supp_succ ih

theorem kap_lead (hN : RegUp N) : ∀ t, (ht : t < n) → kap N t ⟨n - 1 - t, by omega⟩ ≠ 0 := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [kap_zero, evec, lastIdx]
    simp
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 : Supp (n - 1 - t) (kap N t) := kap_supp hN t
    have e : n - 1 - t = (n - 1 - (t + 1)) + 1 := by omega
    have hj : (n - 1 - (t + 1)) + 1 < n := by omega
    rw [e] at h2
    have := hN.lead hj h2
    rw [kap_succ]
    rw [this]
    refine mul_ne_zero (hN.2 _ _ rfl) ?_
    have e2 : (⟨n - 1 - (t + 1) + 1, hj⟩ : Fin n) = ⟨n - 1 - t, by omega⟩ := Fin.ext (by simp only; omega)
    rw [e2]; exact h1

theorem kap_n (hN : RegUp N) : kap N n = 0 := by
  have hn := NeZero.pos n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [kap_succ]
  exact hN.mulVec_eq_zero (by simpa using kap_supp hN m)

end CFSG.LeanEval.Ore.GLNielsen
