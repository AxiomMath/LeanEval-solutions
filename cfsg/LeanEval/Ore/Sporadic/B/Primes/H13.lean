module

public import LeanEval.Ore.Sporadic.B.Primes.Cyc
public import CFSG.Permutation.SymmetricCoxeter

/-!
# H13: `C(t) = ⟨t⟩ × S4` from Coxeter data

`h13_cover`: `t` of order 13, `x t x⁻¹ = t²`, Coxeter generators `s1 s2 s3` of an `S4` commuting with
`t` and `x` (with `s1 s3 ≠ 1`), `|C(t)| ≤ 312`, and the three witnesses `t s1` (26b), `t s1 s3` (26a),
`t s1 s2 s3` (52a) give `HOdd 13 {t, t⁻¹}` (in the unfolded form of `cyc_cover`).
-/

public section

namespace CFSG.LeanEval.Ore

open Equiv CFSG.Permutation.SymmetricCoxeter

variable {G : Type*} [Group G]

/-- the normal closure of any `σ ≠ 1` in `S4` contains `(01)(23)` (as one or two conjugates) -/
theorem s4_klein_of_ne_one : ∀ σ : Perm (Fin 4), σ ≠ 1 → ∃ τ υ : Perm (Fin 4),
    τ * σ * τ⁻¹ * (υ * σ * υ⁻¹) = swap 0 1 * swap 2 3 ∨ τ * σ * τ⁻¹ = swap 0 1 * swap 2 3 := by
  decide +kernel

/-- Elements of `S₄` of order prime to 3 have exponent dividing 8. -/
theorem s4_pow8 (k : Perm (Fin 4)) (h : ¬ 3 ∣ orderOf k) : k ^ 8 = 1 := by
  have h24 : orderOf k ∣ 3 * 8 := by
    have := orderOf_dvd_card (x := k)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  have hco : (orderOf k).Coprime 3 :=
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h)
  exact orderOf_dvd_iff_pow_eq_one.1 (hco.dvd_of_dvd_mul_left h24)

/-- fusion in `S4`: every element of order dividing 8 is conjugate to one of the four reps -/
theorem s4_fus : ∀ k : Perm (Fin 4), k ^ 8 = 1 → ∃ r ∈ ([1, swap 0 1, swap 0 1 * swap 2 3,
    swap 0 1 * swap 1 2 * swap 2 3] : List (Perm (Fin 4))), ∃ τ : Perm (Fin 4), τ * r * τ⁻¹ = k := by
  decide +kernel

/-- `2` is a primitive root mod 13: every nonzero residue is a power of 2. -/
theorem two_pow_mod_13 : ∀ i, i < 13 → 0 < i → ∃ j, j < 13 ∧ (2 ^ j * 1) % 13 = i := by decide

/-- The H13 covering lemma; see the module docstring. -/
theorem h13_cover [Finite G] {t x s1 s2 s3 : G} (ht : orderOf t = 13) (hx : x * t * x⁻¹ = t ^ 2)
    (h1 : s1 * s1 = 1) (h2 : s2 * s2 = 1) (h3 : s3 * s3 = 1)
    (b12 : s1 * s2 * s1 = s2 * s1 * s2) (b23 : s2 * s3 * s2 = s3 * s2 * s3) (c13 : s1 * s3 = s3 * s1)
    (n13 : s1 * s3 ≠ 1)
    (ht1 : s1 * t = t * s1) (ht2 : s2 * t = t * s2) (ht3 : s3 * t = t * s3)
    (hx1 : x * s1 = s1 * x) (hx2 : x * s2 = s2 * x) (hx3 : x * s3 = s3 * x)
    (hcard : Nat.card (Subgroup.centralizer ({t} : Set G)) ≤ 312)
    (w1 : t * s1 ∈ commutatorSet G) (w2 : t * (s1 * s3) ∈ commutatorSet G)
    (w3 : t * (s1 * s2 * s3) ∈ commutatorSet G) :
    ∀ t' ∈ ({t, t⁻¹} : Set G), ∀ g ∈ Subgroup.centralizer {t'}, t' ∈ Subgroup.zpowers g →
      (∀ q, q.Prime → q ≠ 2 → q < 13 → ¬ q ∣ orderOf g) → g ∈ commutatorSet G := by
  classical
  let xs : ℕ → G := fun i => if i = 0 then s1 else if i = 1 then s2 else if i = 2 then s3 else 1
  have hxs : IsCoxeterA 3 xs := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩
    · interval_cases i
      · exact h1
      · exact h2
      · exact h3
    · have : i < 2 := by omega
      interval_cases i
      · exact b12
      · exact b23
    · obtain rfl : i = 0 := by omega
      obtain rfl : j = 2 := by omega
      exact c13
  obtain ⟨ψ, hψ⟩ := exists_hom_perm 3 xs hxs
  have e0 : ψ (swap 0 1) = s1 := by have := hψ 0 (by norm_num); rwa [adjSwap_of_lt (by norm_num)] at this
  have e1 : ψ (swap 1 2) = s2 := by have := hψ 1 (by norm_num); rwa [adjSwap_of_lt (by norm_num)] at this
  have e2 : ψ (swap 2 3) = s3 := by have := hψ 2 (by norm_num); rwa [adjSwap_of_lt (by norm_num)] at this
  -- `ψ` commutes with anything commuting with the generators
  have hcomm : ∀ y : G, (∀ i, i < 3 → xs i * y = y * xs i) → ∀ σ, ψ σ * y = y * ψ σ := by
    intro y hy σ
    have hle : Subgroup.closure (adjSwap 3 '' Set.Iio 3) ≤ (Subgroup.centralizer ({y} : Set G)).comap ψ := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff, hψ i hi]
      exact hy i hi
    have hσ : σ ∈ (Subgroup.centralizer ({y} : Set G)).comap ψ := by
      apply hle; rw [closure_adjSwap]; exact Subgroup.mem_top σ
    exact (Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_comap.1 hσ))
  have htψ : ∀ k, ψ k * t = t * ψ k := hcomm t fun i hi => by
    interval_cases i
    · exact ht1
    · exact ht2
    · exact ht3
  have hxψ : ∀ k, x * ψ k = ψ k * x := fun k => (hcomm x (fun i hi => by
    interval_cases i
    · exact hx1.symm
    · exact hx2.symm
    · exact hx3.symm) k).symm
  have hc : ψ (swap 0 1 * swap 2 3) = s1 * s3 := by rw [map_mul, e0, e2]
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    by_contra hne
    obtain ⟨τ, υ, h | h⟩ := s4_klein_of_ne_one σ hne
    · apply n13; rw [← hc, ← h]; simp [hσ]
    · apply n13; rw [← hc, ← h]; simp [hσ]
  have hS4 : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have hp13 : Nat.Prime 13 := by decide
  refine cyc_cover (p := 13) (a := 2) hp13 ht hx ψ hinj
    (by rw [hS4]; decide) htψ hxψ
    (by rw [hS4]; exact hcard)
    (fun k => k ^ 8 = 1) (fun k hk => s4_pow8 k (hk 3 Nat.prime_three (by norm_num) (by norm_num)))
    [(1, 1), (1, swap 0 1), (1, swap 0 1 * swap 2 3), (1, swap 0 1 * swap 1 2 * swap 2 3)] ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp only [map_one, mul_one, pow_one]
      exact zpowers_subset_commutatorSet hp13 ht hx (by decide) (Subgroup.mem_zpowers t)
    · simp only [pow_one, e0]; exact w1
    · simp only [pow_one, map_mul, e0, e2]; exact w2
    · simp only [pow_one, map_mul, e0, e1, e2]; exact w3
  · intro i hi hi0 k hk
    obtain ⟨j, hj, hji⟩ := two_pow_mod_13 i hi hi0
    obtain ⟨r, hr, τ, hτ⟩ := s4_fus k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., j, hj, τ, hji, hτ⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), j, hj, τ, hji, hτ⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), j, hj, τ, hji, hτ⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))), j, hj, τ, hji, hτ⟩

end CFSG.LeanEval.Ore
