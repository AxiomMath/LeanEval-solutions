module

public import LeanEval.Ore.Sporadic.M3B.Coset
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace CFSG.LeanEval.Ore.M3B

open MulAction

variable {G : Type*} [Group G] [Finite G]

/-- A finite action in which the point `x₀` is fixed and every other orbit has size divisible
by `d` has `Nat.card ≡ 1 mod d`. -/
theorem card_dvd_sub_one_of_orbits {R X : Type*} [Group R] [MulAction R X] [Finite X]
    [Finite R] (x₀ : X) (hx₀ : ∀ r : R, r • x₀ = x₀) (d : ℕ)
    (h : ∀ x : X, x ≠ x₀ → d ∣ Nat.card (orbit R x)) : d ∣ Nat.card X - 1 := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite R
  have e := selfEquivSigmaOrbits R X
  rw [Nat.card_congr e, Nat.card_sigma]
  set ω₀ : Quotient (orbitRel R X) := Quotient.mk _ x₀
  have hmem : ω₀ ∈ (Finset.univ : Finset (Quotient (orbitRel R X))) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hmem]
  have h1 : Nat.card (orbit R (ω₀.out)) = 1 := by
    have : orbit R ω₀.out = {x₀} := by
      have hr : Quotient.mk (orbitRel R X) ω₀.out = ω₀ := Quotient.out_eq _
      have hrel : (orbitRel R X) ω₀.out x₀ := Quotient.exact hr
      rw [orbitRel_apply] at hrel
      obtain ⟨r, hr'⟩ := mem_orbit_iff.mp (mem_orbit_symm.mp hrel)
      ext y
      simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨s, rfl⟩
        have : ω₀.out = x₀ := by
          obtain ⟨t, ht⟩ := mem_orbit_iff.mp hrel
          rw [← ht]; exact hx₀ t
        rw [this]; exact hx₀ s
      · rintro rfl
        have : ω₀.out = y := by
          obtain ⟨t, ht⟩ := mem_orbit_iff.mp hrel
          rw [← ht]; exact hx₀ t
        rw [this]; exact mem_orbit_self _
    rw [this]; simp
  rw [h1, Nat.add_sub_cancel_left]
  refine Finset.dvd_sum fun ω hω => h _ ?_
  intro hx
  have : ω = ω₀ := by
    rw [← Quotient.out_eq ω, hx]
  exact (Finset.ne_of_mem_erase hω) this

variable {p : ℕ}

theorem index_modEq_of_stab (H R : Subgroup G) (hp : p.Prime) (hR : R ≤ H) {k j : ℕ}
    (hk : Nat.card R = p ^ k) (hj : j ≤ k)
    (hst : ∀ a : G, a ∉ H → Nat.card (stabilizer R (a : G ⧸ H)) ≤ p ^ j) :
    p ^ (k - j) ∣ H.index - 1 := by
  rw [Subgroup.index]
  refine card_dvd_sub_one_of_orbits (R := R) (((1 : G) : G ⧸ H)) ?_ _ ?_
  · intro r
    rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul]
    exact QuotientGroup.eq.mpr (by simpa using hR r.2)
  · intro x hx
    induction x using QuotientGroup.induction_on with
    | H a =>
      have ha : a ∉ H := fun h => hx (QuotientGroup.eq.mpr (by simpa using h))
      have hm : Nat.card (orbit R (a : G ⧸ H)) * Nat.card (stabilizer R (a : G ⧸ H))
          = p ^ k := by
        classical
        have := Fintype.ofFinite R
        have := Fintype.ofFinite (orbit R (a : G ⧸ H))
        have := Fintype.ofFinite (stabilizer R (a : G ⧸ H))
        have h0 := card_orbit_mul_card_stabilizer_eq_card_group R (a : G ⧸ H)
        simp only [← Nat.card_eq_fintype_card] at h0
        rw [h0, hk]
      have hd : Nat.card (stabilizer R (a : G ⧸ H)) ∣ p ^ k := ⟨_, by rw [← hm]; ring⟩
      obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hp).mp hd
      have hij : i ≤ j := by
        have := hst a ha
        rw [he] at this
        exact (Nat.pow_le_pow_iff_right hp.one_lt).mp this
      rw [he] at hm
      have : Nat.card (orbit R (a : G ⧸ H)) = p ^ (k - i) := by
        have hpos : 0 < p ^ i := pow_pos hp.pos i
        apply Nat.eq_of_mul_eq_mul_right hpos
        rw [hm, ← pow_add, Nat.sub_add_cancel hi]
      rw [this]
      exact pow_dvd_pow p (by omega)

/-- If every element of `S` has a unique fixed point on `G ⧸ H`, and every subgroup of `R`
avoiding `S` has order at most `p ^ j`, then `p ^ (k - j) ∣ index - 1`. -/
theorem index_modEq_of_avoid (H R : Subgroup G) (hp : p.Prime) (hR : R ≤ H) {k j : ℕ}
    (hk : Nat.card R = p ^ k) (hj : j ≤ k) (S : Set G) (hS : ∀ x ∈ S, FixUnique H x)
    (hav : ∀ P : Subgroup G, P ≤ R → (∀ x ∈ P, x ∉ S) → Nat.card P ≤ p ^ j) :
    p ^ (k - j) ∣ H.index - 1 := by
  refine index_modEq_of_stab H R hp hR hk hj fun a ha => ?_
  have key := hav ((stabilizer R (a : G ⧸ H)).map R.subtype) (by
    rintro _ ⟨r, -, rfl⟩; exact r.2) (by
    rintro _ ⟨r, hr, rfl⟩ hxS
    apply ha
    have hf : ∀ b : G, b⁻¹ * R.subtype r * b ∈ H → b ∈ H := hS _ hxS
    have hr' : r • (a : G ⧸ H) = a := hr
    rw [Subgroup.smul_def, MulAction.Quotient.smul_mk] at hr'
    exact hf a ((smul_quotient_mk_eq_iff _ a H).mp (by simpa using hr')))
  rwa [Nat.card_congr (Subgroup.equivMapOfInjective _ R.subtype R.subtype_injective).toEquiv.symm]
    at key

end CFSG.LeanEval.Ore.M3B
