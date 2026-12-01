module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Lifting a generating statement mod `p` to units mod `2p`
-/

public section

namespace CFSG.LeanEval.Ore.M.NonReal

theorem lift_gen {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hgen : ∀ u, 0 < u → u < p → ∃ j, j < p ∧ (u ≡ r ^ j [MOD p] ∨ u + r ^ j ≡ 0 [MOD p]))
    {r' : ℕ} (hr'odd : r' % 2 = 1) (hr' : r' ≡ r [MOD p]) :
    ∀ u, u < 2 * p → u.Coprime (2 * p) →
      ∃ l : List ℕ, (∀ x ∈ l, x ∈ [r']) ∧ (u ≡ l.prod [MOD 2 * p] ∨ u + l.prod ≡ 0 [MOD 2 * p]) := by
  intro u hu hc
  have hc2 : Nat.gcd u 2 = 1 := Nat.Coprime.coprime_dvd_right (Dvd.intro p rfl) hc
  have hcp : Nat.gcd u p = 1 := Nat.Coprime.coprime_dvd_right (Dvd.intro_left 2 rfl) hc
  have hu2 : u % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ u := by omega
    have := Nat.gcd_eq_right hd
    omega
  have hv0 : 0 < u % p := by
    by_contra h
    have hd : p ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.gcd_eq_right hd
    have := hp.two_le
    omega
  obtain ⟨j, hj, hjv⟩ := hgen (u % p) hv0 (Nat.mod_lt _ hp.pos)
  refine ⟨List.replicate j r', fun x hx => by simp [List.eq_of_mem_replicate hx], ?_⟩
  rw [List.prod_replicate]
  have hu_v : u ≡ u % p [MOD p] := (Nat.mod_modEq u p).symm
  have hrj : r' ^ j ≡ r ^ j [MOD p] := hr'.pow j
  have hodd : r' ^ j % 2 = 1 := by
    rw [Nat.pow_mod, hr'odd]; simp
  have hco : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  rcases hjv with h | h
  · left
    have h1 : u ≡ r' ^ j [MOD p] := hu_v.trans (h.trans hrj.symm)
    have h2 : u ≡ r' ^ j [MOD 2] := by unfold Nat.ModEq; rw [hu2, hodd]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hco).1 ⟨h2, h1⟩
  · right
    have h1 : u + r' ^ j ≡ 0 [MOD p] := (hu_v.add hrj).trans h
    have h2 : u + r' ^ j ≡ 0 [MOD 2] := by unfold Nat.ModEq; omega
    exact (Nat.modEq_and_modEq_iff_modEq_mul hco).1 ⟨h2, h1⟩

end CFSG.LeanEval.Ore.M.NonReal
