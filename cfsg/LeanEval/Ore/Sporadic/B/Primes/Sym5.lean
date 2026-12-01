module

public import LeanEval.Ore.Sporadic.Local.Absorb
public import LeanEval.Ore.Sporadic.B.Primes.Generic
public import LeanEval.Ore.Sporadic.Criteria
public import LeanEval.Ore.Alternating
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# The `⟨y⟩ × S₅` covering step

Representatives of odd permutations in `S₅` and the cover lemma `sym5_cover` for the central-product
structure `⟨y⟩ × ψ(S₅)`.
-/

public section

namespace CFSG.LeanEval.Ore

open Equiv

/-- The 4-cycle `(0 1 2 3)` as a product of transpositions. -/
@[expose] def c4 : Perm (Fin 5) := swap 0 1 * swap 1 2 * swap 2 3

/-- Odd permutations of `S₅` of order dividing 4 are conjugate to `(0 1)` or the 4-cycle `c4`. -/
theorem odd_rep_sym5 : ∀ σ : Perm (Fin 5), Perm.sign σ = -1 → σ ^ 4 = 1 →
    ∃ τ : Perm (Fin 5), τ * σ * τ⁻¹ = swap 0 1 ∨ τ * σ * τ⁻¹ = c4 := by
  decide +kernel

variable {G : Type*} [Group G]

/-- Central-product structure `⟨y⟩ × ψ(S₅)` with a normaliser element acting on `y` by `a`:
all `y ^ i ψ σ` with `σ` even, or `σ` of order dividing 4 (and `p ∤ i`), are commutators,
once `y ψ(swap 0 1)` and `y ψ(c4)` are. -/
theorem sym5_cover (y n : G) (ψ : Perm (Fin 5) →* G) {p a : ℕ} (hp : p.Prime)
    (hy : orderOf y = p) (hn : n * y * n⁻¹ = y ^ a) (ha : Nat.Coprime (a - 1) p)
    (hgen : ∀ i, i < p → 0 < i → ∃ j, j < p ∧ a ^ j % p = i)
    (hyψ : ∀ σ, ψ σ * y = y * ψ σ) (hnψ : ∀ σ, n * ψ σ = ψ σ * n)
    (w1 : y * ψ (swap 0 1) ∈ commutatorSet G) (w2 : y * ψ c4 ∈ commutatorSet G)
    (i : ℕ) (σ : Perm (Fin 5)) (hσ : σ ∈ alternatingGroup (Fin 5) ∨ σ ^ 4 = 1)
    (hi : σ ∈ alternatingGroup (Fin 5) ∨ ¬ p ∣ i) : y ^ i * ψ σ ∈ commutatorSet G := by
  by_cases he : σ ∈ alternatingGroup (Fin 5)
  · -- even case: absorption into `K = ψ(A₅)`
    have hap : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · simp at ha; exact absurd ha hp.ne_one
      · exact h
    have := pow_mul_mem_commutatorSet ((alternatingGroup (Fin 5)).map ψ) y n p (a - 1) hp hy
      (by rw [Nat.sub_add_cancel hap]; exact hn) ha
      (by
        rintro _ ⟨k, -, rfl⟩
        exact (hyψ k).symm)
      (by
        rintro _ ⟨k, -, rfl⟩
        exact hnψ k)
      (by
        rintro _ ⟨k, hk, rfl⟩
        obtain ⟨a', b', hab⟩ := (ore_alternating 5 le_rfl ▸ Set.mem_univ (⟨k, hk⟩ : alternatingGroup (Fin 5)))
        exact ⟨ψ a', ⟨a', a'.2, rfl⟩, ψ b', ⟨b', b'.2, rfl⟩, by
          rw [← map_commutatorElement]; congr 1; exact congrArg Subtype.val hab⟩)
      i (ψ σ) ⟨σ, he, rfl⟩
    exact this
  · have hs4 : σ ^ 4 = 1 := hσ.resolve_left he
    have hpi : ¬ p ∣ i := hi.resolve_left he
    have hsign : Perm.sign σ = -1 := by
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h
      · exact absurd (Perm.mem_alternatingGroup.2 h) he
      · exact h
    obtain ⟨τ, hτ⟩ := odd_rep_sym5 σ hsign hs4
    have hpos : 0 < i % p := Nat.pos_of_ne_zero fun h => hpi (Nat.dvd_of_mod_eq_zero h)
    obtain ⟨j, -, hj⟩ := hgen (i % p) (Nat.mod_lt _ hp.pos) hpos
    have hc : n ^ j * y * (n ^ j)⁻¹ = y ^ i := by
      rw [conj_pow_pow_eq hn j, pow_eq_pow_iff_modEq, hy]
      calc a ^ j ≡ a ^ j % p [MOD p] := (Nat.mod_modEq _ _).symm
        _ = i % p := hj
        _ ≡ i [MOD p] := Nat.mod_modEq _ _
    have hcψ : ∀ σ, n ^ j * ψ σ = ψ σ * n ^ j := fun σ =>
      (Commute.pow_left (show Commute n (ψ σ) from hnψ σ) j).eq
    have key : ∀ σ0, y * ψ σ0 ∈ commutatorSet G → ∀ τ : Perm (Fin 5), τ * σ * τ⁻¹ = σ0 →
        y ^ i * ψ σ ∈ commutatorSet G := by
      intro σ0 hw τ hτ0
      have h1 := conj_mem_commutatorSet hw (ψ τ⁻¹ * n ^ j)
      have e : ψ τ⁻¹ * n ^ j * (y * ψ σ0) * (ψ τ⁻¹ * n ^ j)⁻¹ = y ^ i * ψ σ := by
        have hσ0 : ψ σ0 = ψ τ * ψ σ * (ψ τ)⁻¹ := by rw [← hτ0, map_mul, map_mul, map_inv]
        have e1 : n ^ j * (y * ψ σ0) * (n ^ j)⁻¹ = y ^ i * ψ σ0 := by
          have := hcψ σ0
          calc n ^ j * (y * ψ σ0) * (n ^ j)⁻¹ = (n ^ j * y * (n ^ j)⁻¹) * (n ^ j * ψ σ0 * (n ^ j)⁻¹) := by
                group
            _ = y ^ i * ψ σ0 := by rw [hc, this]; group
        have hu : ψ τ * y ^ i = y ^ i * ψ τ := (Commute.pow_right (show Commute (ψ τ) y from hyψ τ) i).eq
        have hu' : (ψ τ)⁻¹ * y ^ i * ψ τ = y ^ i := by
          rw [mul_assoc, ← hu]; group
        rw [map_inv]
        calc (ψ τ)⁻¹ * n ^ j * (y * ψ σ0) * ((ψ τ)⁻¹ * n ^ j)⁻¹
            = (ψ τ)⁻¹ * (n ^ j * (y * ψ σ0) * (n ^ j)⁻¹) * ψ τ := by group
          _ = (ψ τ)⁻¹ * (y ^ i * (ψ τ * ψ σ * (ψ τ)⁻¹)) * ψ τ := by rw [e1, hσ0]
          _ = ((ψ τ)⁻¹ * y ^ i * ψ τ) * ψ σ * ((ψ τ)⁻¹ * ψ τ) := by group
          _ = y ^ i * ψ σ := by rw [hu']; group
      rwa [e] at h1
    rcases hτ with h | h
    · exact key _ w1 τ h
    · exact key _ w2 τ h

end CFSG.LeanEval.Ore
