module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFree
public import Mathlib.Data.Nat.Factorization.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# Cube-free moduli and conductor height

Arithmetic adapters for the frozen cube-free predicate and the real conductor
parameter appearing in the Dirichlet Weyl bound.
-/

namespace Nat

theorem IsCubeFree'.ne_zero {q : ℕ} (hq : q.IsCubeFree') : q ≠ 0 := by
  intro hq0
  have h := hq 0 (by simp [hq0])
  exact Nat.zero_ne_one h

theorem isCubeFree_one : IsCubeFree' 1 := by
  intro k hk
  have h := Nat.pow_eq_one.mp (Nat.eq_one_of_dvd_one hk)
  simpa using h

theorem IsCubeFree'.of_dvd {q d : ℕ} (hq : q.IsCubeFree') (hdq : d ∣ q) :
    d.IsCubeFree' := by
  intro k hk
  exact hq k (dvd_trans hk hdq)

theorem IsCubeFree'.prime_cube_not_dvd {q p : ℕ} (hq : q.IsCubeFree')
    (hp : p.Prime) : ¬p ^ 3 ∣ q := by
  intro h
  exact hp.ne_one (hq p h)

theorem isCubeFree_iff_prime_cube_not_dvd {q : ℕ} :
    q.IsCubeFree' ↔ ∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ q := by
  constructor
  · intro hq p hp
    exact hq.prime_cube_not_dvd hp
  · intro hq k hk
    by_contra hk1
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
    exact hq p hp (dvd_trans (pow_dvd_pow_of_dvd hpk 3) hk)

theorem IsCubeFree'.factorization_lt_three {q p : ℕ} (hq : q.IsCubeFree')
    (hp : p.Prime) : q.factorization p < 3 := by
  apply Nat.lt_of_not_ge
  intro h
  exact hq.prime_cube_not_dvd hp ((hp.pow_dvd_iff_le_factorization hq.ne_zero).2 h)

theorem isCubeFree_iff_factorization_lt_three {q : ℕ} (hq : q ≠ 0) :
    q.IsCubeFree' ↔ ∀ p : ℕ, p.Prime → q.factorization p < 3 := by
  rw [isCubeFree_iff_prime_cube_not_dvd]
  constructor
  · intro h p hp
    exact Nat.lt_of_not_ge (fun hle => h p hp ((hp.pow_dvd_iff_le_factorization hq).2 hle))
  · intro h p hp hpd
    exact Nat.not_le_of_lt (h p hp) ((hp.pow_dvd_iff_le_factorization hq).1 hpd)

end Nat

namespace DirichletWeylBound

theorem one_le_height (t : ℝ) : 1 ≤ 1 + |t| := by
  exact le_add_of_nonneg_right (abs_nonneg t)

theorem height_pos (t : ℝ) : 0 < 1 + |t| := by
  exact lt_of_lt_of_le zero_lt_one (one_le_height t)

theorem one_le_conductor_height (q : ℕ) [NeZero q] (t : ℝ) :
    1 ≤ (q : ℝ) * (1 + |t|) := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  calc
    1 ≤ (q : ℝ) := hq
    _ ≤ (q : ℝ) * (1 + |t|) :=
      le_mul_of_one_le_right (le_trans zero_le_one hq) (one_le_height t)

theorem conductor_height_pos (q : ℕ) [NeZero q] (t : ℝ) :
    0 < (q : ℝ) * (1 + |t|) := by
  exact lt_of_lt_of_le zero_lt_one (one_le_conductor_height q t)

end DirichletWeylBound
