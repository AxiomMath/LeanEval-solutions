module

public import Mathlib.Algebra.Group.Conj
public import LeanEval.Ore.Sporadic.Local.L2
import Mathlib.Tactic.Group

/-!
# HH-0: every element of a local subgroup `H = E.K` is a commutator, from the per-class coset data

Like `Local/Assemble.pelem_mem_commutatorSet`, but with no `p`-element and Sylow hypotheses: `θ : H → K` is onto
with kernel `E`, the cosets `c i · E` lie in `commutatorSet G`, and every `θ h` is conjugate to some `θ (c i)`.
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local

variable {G K : Type*} [Group G] [Group K] {ι : Type*}

theorem elem_mem_commutatorSet (H E : Subgroup G) (hEH : E ≤ H) (θ : H →* K)
    (hθ : Function.Surjective θ) (hker : ∀ h : H, θ h = 1 ↔ (h : G) ∈ E)
    (c : ι → H) (hcls : ∀ i, ∀ v ∈ E, (c i : G) * v ∈ commutatorSet G)
    (hcov : ∀ h : H, ∃ i, IsConj (θ (c i)) (θ h)) :
    ∀ h : H, (h : G) ∈ commutatorSet G := by
  intro h
  obtain ⟨i, hi⟩ := hcov h
  obtain ⟨k, hk⟩ := isConj_iff.1 hi
  obtain ⟨u, rfl⟩ := hθ k
  have hE : ((c i)⁻¹ * (u⁻¹ * h * u) : H) ∈ E.subgroupOf H := by
    rw [Subgroup.mem_subgroupOf, ← hker]
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← hk]
    group
  have h1 := hcls i _ (Subgroup.mem_subgroupOf.1 hE)
  have h2 : (c i : G) * (((c i)⁻¹ * (u⁻¹ * h * u) : H) : G) = (u : G)⁻¹ * (h : G) * u := by
    simp
  rw [h2] at h1
  have h3 := conj_mem_commutatorSet (g := (u : G)) h1
  have e : (u : G) * ((u : G)⁻¹ * (h : G) * u) * (u : G)⁻¹ = h := by group
  rwa [e] at h3

end CFSG.LeanEval.Ore.Sporadic.Local
