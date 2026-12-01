module

public import LeanEval.Ore.Sporadic.Criteria
public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Orbit lemma for non-real classes

If `w` has order `n`, `w ^ m₀` is a commutator (`m₀` prime to `n`) and normalisers realise the multipliers
`r ∈ R` (`c w c⁻¹ = w ^ r`), then every `w ^ m` (`m` prime to `n`) is a commutator as soon as every unit
`u` is `± ∏ R-word` (`hgen`), since commutators are closed under conjugation and inversion.
-/

public section

namespace CFSG.LeanEval.Ore.M.NonReal

variable {G : Type*} [Group G]

theorem prod_mem_commutatorSet {w : G} (R : List ℕ) (hR : ∀ r ∈ R, ∃ c : G, c * w * c⁻¹ = w ^ r)
    {m₀ : ℕ} (h0 : w ^ m₀ ∈ commutatorSet G) :
    ∀ l : List ℕ, (∀ r ∈ l, r ∈ R) → w ^ (m₀ * l.prod) ∈ commutatorSet G := by
  intro l
  induction l with
  | nil => intro _; simpa using h0
  | cons r l ih =>
    intro hl
    obtain ⟨c, hc⟩ := hR r (hl r List.mem_cons_self)
    have h1 := conj_mem_commutatorSet (ih fun x hx => hl x (List.mem_cons_of_mem _ hx)) c
    have e : c * w ^ (m₀ * l.prod) * c⁻¹ = w ^ (m₀ * (r :: l).prod) := by
      rw [← conj_pow, hc, ← pow_mul, List.prod_cons]
      congr 1; ring
    rwa [e] at h1

theorem mem_of_orbit {w : G} {n : ℕ} (hw : orderOf w = n) (R : List ℕ)
    (hR : ∀ r ∈ R, ∃ c : G, c * w * c⁻¹ = w ^ r)
    (hgen : ∀ u, u < n → u.Coprime n → ∃ l : List ℕ, (∀ r ∈ l, r ∈ R) ∧
      (u ≡ l.prod [MOD n] ∨ u + l.prod ≡ 0 [MOD n]))
    {m₀ : ℕ} (hm₀ : m₀.Coprime n) (h0 : w ^ m₀ ∈ commutatorSet G) :
    ∀ m, m.Coprime n → w ^ m ∈ commutatorSet G := by
  intro m hm
  rcases Nat.lt_or_ge 1 n with hn | hn
  · obtain ⟨m', hm'lt, hm'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hm₀ hn
    have hm'mod : m₀ * m' ≡ 1 [MOD n] := by
      unfold Nat.ModEq; rw [hm', Nat.mod_eq_of_lt hn]
    have hm'c : m'.Coprime n :=
      Nat.coprime_of_mul_modEq_one m₀ (by rw [mul_comm]; exact hm'mod)
    have hu : (m * m' % n).Coprime n := by
      have hc := Nat.Coprime.mul_left hm hm'c
      have : Nat.gcd (m * m' % n) n = Nat.gcd n (m * m') := (Nat.gcd_rec n (m * m')).symm
      rw [Nat.Coprime, this, Nat.gcd_comm]; exact hc
    obtain ⟨l, hl, hor⟩ := hgen (m * m' % n) (Nat.mod_lt _ (by omega)) hu
    have key := prod_mem_commutatorSet R hR h0 l hl
    have hum : m * m' % n ≡ m * m' [MOD n] := Nat.mod_modEq _ _
    have hmu : m₀ * (m * m' % n) ≡ m [MOD n] := by
      have h1 : m₀ * (m * m' % n) ≡ m₀ * (m * m') [MOD n] := hum.mul_left m₀
      have h2 : m * (m₀ * m') ≡ m * 1 [MOD n] := hm'mod.mul_left m
      have e : m₀ * (m * m') = m * (m₀ * m') := by ring
      rw [e] at h1
      simpa using h1.trans h2
    rcases hor with h1 | h1
    · have : m₀ * l.prod ≡ m [MOD n] := (h1.symm.mul_left m₀).trans hmu
      have e : w ^ m = w ^ (m₀ * l.prod) := (pow_eq_pow_iff_modEq.2 (by rw [hw]; exact this.symm))
      rw [e]; exact key
    · have h2 : m + m₀ * l.prod ≡ 0 [MOD n] := by
        have a1 : m ≡ m₀ * (m * m' % n) [MOD n] := hmu.symm
        have a2 : m + m₀ * l.prod ≡ m₀ * (m * m' % n) + m₀ * l.prod [MOD n] := a1.add_right _
        have a3 : m₀ * (m * m' % n) + m₀ * l.prod = m₀ * (m * m' % n + l.prod) := by ring
        rw [a3] at a2
        have a4 : m₀ * (m * m' % n + l.prod) ≡ m₀ * 0 [MOD n] := h1.mul_left m₀
        simpa using a2.trans a4
      have h3 : w ^ m * w ^ (m₀ * l.prod) = 1 := by
        rw [← pow_add]
        exact orderOf_dvd_iff_pow_eq_one.1 (by rw [hw]; exact (Nat.modEq_zero_iff_dvd.1 h2))
      have : w ^ m = (w ^ (m₀ * l.prod))⁻¹ := eq_inv_of_mul_eq_one_left h3
      rw [this]; exact inv_mem_commutatorSet key
  · rcases Nat.lt_or_ge 0 n with hn0 | hn0
    · have hn1 : n = 1 := by omega
      subst hn1
      have : w = 1 := orderOf_eq_one_iff.1 hw
      subst this
      exact ⟨1, 1, by simp⟩
    · have hn0' : n = 0 := by omega
      subst hn0'
      have h1 : m = 1 := (Nat.coprime_zero_right m).1 hm
      have h2 : m₀ = 1 := (Nat.coprime_zero_right m₀).1 hm₀
      subst h1; subst h2; exact h0

end CFSG.LeanEval.Ore.M.NonReal
