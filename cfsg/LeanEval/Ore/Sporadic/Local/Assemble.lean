module

public import LeanEval.Ore.Sporadic.Local.L2
public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group

/-!
# Route R3 (ii), assembly: `p`-elements via a local subgroup `H = E.K`

`θ : H → K` with kernel `E`; coset representatives `c i ∈ H` with `c i · E ⊆ commutatorSet G`; every
`θ h` (`h` a `p`-element of `H`) is conjugate to some `θ (c i)`; every `p`-element of `G` is conjugate
into `H` (Sylow).  Then every `p`-element of `G` is a commutator (`pelem_mem_commutatorSet`).
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local

variable {G K : Type*} [Group G] [Group K] {ι : Type*}

theorem pelem_mem_commutatorSet (p : ℕ) (H E : Subgroup G) (hEH : E ≤ H) (θ : H →* K)
    (hθ : Function.Surjective θ) (hker : ∀ h : H, θ h = 1 ↔ (h : G) ∈ E)
    (c : ι → H) (hcls : ∀ i, ∀ v ∈ E, (c i : G) * v ∈ commutatorSet G)
    (hcov : ∀ h : H, (∃ N : ℕ, h ^ (p ^ N) = 1) → ∃ i, IsConj (θ (c i)) (θ h))
    (hSyl : ∀ g : G, (∃ N : ℕ, g ^ (p ^ N) = 1) → ∃ t : G, t * g * t⁻¹ ∈ H) :
    ∀ g : G, (∃ N : ℕ, g ^ (p ^ N) = 1) → g ∈ commutatorSet G := by
  intro g hg
  obtain ⟨t, ht⟩ := hSyl g hg
  let h : H := ⟨t * g * t⁻¹, ht⟩
  have hh : ∃ N : ℕ, h ^ (p ^ N) = 1 := by
    obtain ⟨N, hN⟩ := hg
    refine ⟨N, Subtype.ext ?_⟩
    simp only [h, Subgroup.coe_pow, Subgroup.coe_one, conj_pow, hN, mul_one, mul_inv_cancel]
  obtain ⟨i, hi⟩ := hcov h hh
  obtain ⟨k, hk⟩ := isConj_iff.1 hi
  obtain ⟨u, rfl⟩ := hθ k
  -- `u (c i) u⁻¹ ≡ h` modulo `E`
  have hE : ((c i)⁻¹ * (u⁻¹ * h * u) : H) ∈ E.subgroupOf H := by
    rw [Subgroup.mem_subgroupOf, ← hker]
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← hk]
    group
  have h1 := hcls i _ (Subgroup.mem_subgroupOf.1 hE)
  have h2 : (c i : G) * (((c i)⁻¹ * (u⁻¹ * h * u) : H) : G) = (u : G)⁻¹ * (t * g * t⁻¹) * u := by
    simp [h]
  rw [h2] at h1
  have h3 := conj_mem_commutatorSet (g := t⁻¹ * u) h1
  have e : t⁻¹ * (u : G) * ((u : G)⁻¹ * (t * g * t⁻¹) * u) * (t⁻¹ * u)⁻¹ = g := by group
  rwa [e] at h3

/-- Sylow: a `p`-subgroup of full `p`-part inside `H` lets every `p`-element be conjugated into `H`. -/
theorem conj_into_of_sylow [Finite G] (p : ℕ) [Fact p.Prime] (H P : Subgroup G) (hPH : P ≤ H)
    (hP : IsPGroup p P) (hcard : Nat.card P = p ^ (Nat.card G).factorization p) :
    ∀ g : G, (∃ N : ℕ, g ^ (p ^ N) = 1) → ∃ t : G, t * g * t⁻¹ ∈ H := by
  intro g ⟨N, hN⟩
  let S : Sylow p G := Sylow.ofCard P hcard
  have hg : IsPGroup p (Subgroup.zpowers g) := by
    rintro ⟨x, hx⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    refine ⟨N, Subtype.ext ?_⟩
    simp only [Subgroup.coe_pow, Subgroup.coe_one]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hN, one_zpow]
  obtain ⟨Q, hQ⟩ := hg.exists_le_sylow
  obtain ⟨t, ht⟩ := MulAction.exists_smul_eq G Q S
  refine ⟨t, hPH ?_⟩
  have hgQ : g ∈ (Q : Subgroup G) := hQ (Subgroup.mem_zpowers g)
  have h1 : t * g * t⁻¹ ∈ ((t • Q : Sylow p G) : Subgroup G) :=
    Subgroup.smul_mem_pointwise_smul g (MulAut.conj t) (Q : Subgroup G) hgQ
  rw [ht] at h1
  exact h1

end CFSG.LeanEval.Ore.Sporadic.Local
