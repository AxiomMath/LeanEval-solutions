module

public import LeanEval.Ore.Sporadic.Local.Cover
public import Mathlib.Tactic.Group

/-!
# Generic glue: elements of a subgroup `H` with a quotient `θ : H →* K` and kernel `E`

If every `K`-class has a representative `c i ∈ H` such that all of the coset `c i · E` consists of
commutators of `G`, then every element of `H` is a commutator of `G`. (Used for `C(3A) → Fi24'`
with `E = ⟨t⟩`, `C(2B)=Hmat → Co1` with `E = Q`.)
-/

public section

namespace CFSG.LeanEval.Ore

variable {G K : Type*} [Group G] [Group K]

theorem elem_mem_commutatorSet {ι : Type*} (H E : Subgroup G) (θ : H →* K)
    (hθ : Function.Surjective θ) (hker : ∀ h : H, θ h = 1 ↔ (h : G) ∈ E)
    (c : ι → H) (hcls : ∀ i, ∀ v ∈ E, (c i : G) * v ∈ commutatorSet G)
    (hcov : ∀ h : H, ∃ i, IsConj (θ (c i)) (θ h)) : ∀ h : H, (h : G) ∈ commutatorSet G := by
  intro h
  obtain ⟨i, hi⟩ := hcov h
  obtain ⟨k, hk⟩ := isConj_iff.1 hi
  obtain ⟨h0, rfl⟩ := hθ k
  set w : H := h0⁻¹ * ((h0 * c i * h0⁻¹)⁻¹ * h) * h0 with hw
  have hθw : θ w = 1 := by
    rw [hw]; simp only [map_mul, map_inv]
    rw [← hk]; group
  have hwE : (w : G) ∈ E := (hker w).1 hθw
  have hh : (h : G) = (h0 : G) * ((c i : G) * (w : G)) * (h0 : G)⁻¹ := by
    have : h = h0 * (c i * w) * h0⁻¹ := by rw [hw]; group
    rw [this]; simp
  rw [hh]
  exact commutatorSet_conj_mem (hcls i _ hwE) _

/-- Predicate version: only the elements `h` with `P h` (`P` conjugation-invariant) are covered. -/
theorem elem_mem_commutatorSet_pred {ι : Type*} (H E : Subgroup G) (θ : H →* K)
    (hθ : Function.Surjective θ) (hker : ∀ h : H, θ h = 1 ↔ (h : G) ∈ E)
    (P : G → Prop) (hP : ∀ x g, P g → P (x * g * x⁻¹))
    (c : ι → H) (hcls : ∀ i, ∀ v ∈ E, P ((c i : G) * v) → (c i : G) * v ∈ commutatorSet G)
    (hcov : ∀ h : H, P (h : G) → ∃ i, IsConj (θ (c i)) (θ h)) :
    ∀ h : H, P (h : G) → (h : G) ∈ commutatorSet G := by
  intro h hPh
  obtain ⟨i, hi⟩ := hcov h hPh
  obtain ⟨k, hk⟩ := isConj_iff.1 hi
  obtain ⟨h0, rfl⟩ := hθ k
  set w : H := h0⁻¹ * ((h0 * c i * h0⁻¹)⁻¹ * h) * h0 with hw
  have hθw : θ w = 1 := by
    rw [hw]; simp only [map_mul, map_inv]
    rw [← hk]; group
  have hwE : (w : G) ∈ E := (hker w).1 hθw
  have hh : (h : G) = (h0 : G) * ((c i : G) * (w : G)) * (h0 : G)⁻¹ := by
    have : h = h0 * (c i * w) * h0⁻¹ := by rw [hw]; group
    rw [this]; simp
  have hPw : P ((c i : G) * (w : G)) := by
    have := hP (h0 : G)⁻¹ _ hPh
    have e : (h0 : G)⁻¹ * (h : G) * ((h0 : G)⁻¹)⁻¹ = (c i : G) * (w : G) := by
      rw [hh]; group
    rwa [e] at this
  rw [hh]
  exact commutatorSet_conj_mem (hcls i _ hwE hPw) _

end CFSG.LeanEval.Ore
