module

public import CFSG.Open.StatedDefs
public import Mathlib.GroupTheory.Commutator.Basic
public import LeanEval.Ore.Basic
public import LeanEval.Ore.Lie.POmegaOdd.Gauss
public import LeanEval.Ore.Lie.POmegaOdd.Criterion
public import LeanEval.Ore.Lie.POmegaOdd.Small

/-!
# Ore for `Ω_{2n+1}(K)`, `K` finite of odd characteristic: split

`ore_omegaOdd_core` is the real content (every element of `Ω = StatedOmega (StatedQuadOdd n K)` is a
commutator of two elements of `Ω`); it is split into a large-field and a small-field case, both open.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open

/-- Large field: `|K| ≥ 4n+3`.  Ellers–Gordeev: Gauss step (open, `Gauss.lean`) plus a regular
square-weight split-torus element. -/
theorem ore_omegaOdd_largeField (n : ℕ) (K : Type) [Field K] [Finite K] (hn : 3 ≤ n)
    (h2 : (2 : K) ≠ 0) (hq : 4 * n + 3 ≤ Nat.card K) :
    ∀ g ∈ StatedOmega (StatedQuadOdd n K), ∃ x ∈ StatedOmega (StatedQuadOdd n K),
      ∃ y ∈ StatedOmega (StatedQuadOdd n K), x * y * x⁻¹ * y⁻¹ = g := by
  obtain ⟨s, hs⟩ := exists_regular_square_weights (n := n) (K := K) hq
  set O := IsoGrp (StatedQuadOdd n K) with hO
  have hΩ : StatedOmega (StatedQuadOdd n K) = ⁅O, O⁆ := statedOmega_eq_IsoGrp _
  have hΩO : StatedOmega (StatedQuadOdd n K) ≤ O := by
    rw [hΩ]
    refine Subgroup.closure_le _ |>.mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact O.mul_mem (O.mul_mem (O.mul_mem ha hb) (O.inv_mem ha)) (O.inv_mem hb)
  have hhΩ : hOdd (s * s) ∈ StatedOmega (StatedQuadOdd n K) := by
    rw [hΩ]; exact hOdd_sq_mem_omega s
  have hUΩ : ∀ (p : Ix n → ℤ) (hp : Function.Injective p),
      ∀ u ∈ unipOdd (K := K) p hp, u ∈ StatedOmega (StatedQuadOdd n K) := by
    intro p hp u hu
    obtain ⟨x, hx, rfl⟩ := regular_unip_left (s * s) hs p hp u hu
    rw [hΩ]
    have := Subgroup.commutator_mem_commutator (O.inv_mem hx.2) (hOdd_mem_iso (s * s))
    simpa [commutatorElement_def] using this
  have hVΩ : ∀ (p : Ix n → ℤ) (hp : Function.Injective p),
      ∀ u ∈ unipOdd (K := K) p hp, u ∈ StatedOmega (StatedQuadOdd n K) := by
    intro p hp u hu
    obtain ⟨x, hx, rfl⟩ := regular_unip_right (s * s) hs p hp u hu
    rw [hΩ]
    have := Subgroup.commutator_mem_commutator (hOdd_mem_iso (s * s)) hx.2
    simpa [commutatorElement_def] using this
  exact commutator_of_gauss_ambient O _ hΩ hΩO
    (unipOdd (K := K) (fun a => - posOdd n a)
        (fun a b hab => posOdd_injective n (neg_injective hab)) : Set _)
    (unipOdd (K := K) (posOdd n) (posOdd_injective n) : Set _)
    (hOdd (s * s)) (fun u hu => hUΩ _ _ u hu) (fun u hu => hVΩ _ _ u hu) hhΩ
    (gauss_omegaOdd n K hn h2 hq)
    (regular_unip_left (s * s) hs _ _) (regular_unip_right (s * s) hs _ _)

/-- Small field: `|K| < 4n+3`, `K` of odd characteristic. (LOST §§4–7 / induction along
orthogonal decompositions `V = V₁ ⊥ V₂`.) -/
theorem ore_omegaOdd_smallField (n : ℕ) (K : Type) [Field K] [Finite K] (hn : 3 ≤ n)
    (h2 : (2 : K) ≠ 0) (hq : Nat.card K < 4 * n + 3) :
    ∀ g ∈ StatedOmega (StatedQuadOdd n K), ∃ x ∈ StatedOmega (StatedQuadOdd n K),
      ∃ y ∈ StatedOmega (StatedQuadOdd n K), x * y * x⁻¹ * y⁻¹ = g :=
  ore_omegaOdd_parabolic n K hn h2

/-- Core case of Ore's conjecture for odd-dimensional orthogonal groups in odd characteristic: for `n ≥ 3`, every element of `Ω_{2n+1}(K)` is a commutator of two elements of `Ω_{2n+1}(K)`. -/
theorem ore_omegaOdd_core (n : ℕ) (K : Type) [Field K] [Finite K] (hn : 3 ≤ n)
    (h2 : (2 : K) ≠ 0) :
    ∀ g ∈ StatedOmega (StatedQuadOdd n K), ∃ x ∈ StatedOmega (StatedQuadOdd n K),
      ∃ y ∈ StatedOmega (StatedQuadOdd n K), x * y * x⁻¹ * y⁻¹ = g := by
  rcases lt_or_ge (Nat.card K) (4 * n + 3) with h | h
  · exact ore_omegaOdd_smallField n K hn h2 h
  · exact ore_omegaOdd_largeField n K hn h2 h

/-- A finite field of cardinality `p ^ k`, `p` an odd prime, has `2 ≠ 0`. -/
theorem two_ne_zero_of_card (K : Type) [Field K] [Finite K] (p k : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : Nat.card K = p ^ k) : (2 : K) ≠ 0 := by
  intro h
  haveI : Fintype K := Fintype.ofFinite K
  have h' : ((2 : ℕ) : K) = 0 := by rwa [Nat.cast_ofNat]
  haveI : CharP K (ringChar K) := ringChar.charP K
  have hd : ringChar K ∣ 2 := (CharP.cast_eq_zero_iff K (ringChar K) 2).1 h'
  obtain ⟨m, hm, hmc⟩ := FiniteField.card K (ringChar K)
  have hc : ringChar K = 2 := (Nat.prime_dvd_prime_iff_eq hm Nat.prime_two).1 hd
  rw [Nat.card_eq_fintype_card] at hk
  have hk' : p ^ k = 2 ^ (m : ℕ) := by rw [← hk, hmc, hc]
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := Fintype.one_lt_card (α := K)
    simp_all
  have : p ∣ 2 ^ (m : ℕ) := hk' ▸ dvd_pow_self p hk0
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this))

/-- Lifting from `Ω` to its projective quotient. -/
theorem commutatorSet_proj_omegaOdd (n : ℕ) (K : Type) [Field K] [Finite K] (hn : 3 ≤ n)
    (h2 : (2 : K) ≠ 0) :
    commutatorSet (StatedProj (StatedOmega (StatedQuadOdd n K))) = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨x, hx, y, hy, hxy⟩ := ore_omegaOdd_core n K hn h2 g.1 g.2
  refine mem_commutatorSet_iff.2 ⟨QuotientGroup.mk ⟨x, hx⟩, QuotientGroup.mk ⟨y, hy⟩, ?_⟩
  rw [commutatorElement_def]
  have : (⟨x, hx⟩ : StatedOmega (StatedQuadOdd n K)) * ⟨y, hy⟩ * ⟨x, hx⟩⁻¹ * ⟨y, hy⟩⁻¹ = g :=
    Subtype.ext hxy
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, this]

end CFSG.LeanEval.Ore
