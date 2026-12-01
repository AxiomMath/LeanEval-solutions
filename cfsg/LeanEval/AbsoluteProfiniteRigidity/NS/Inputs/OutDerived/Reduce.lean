module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived.Basic

/-! # Reduction of `OutDerivedBound` to a bound on derived length of `Out S` -/

public section

namespace NikolovSegal.OutDerived

universe u

theorem outDerivedBound_of_outer (ℓ : ℕ)
    (h : ∀ (X : Type u) [Group X] [Finite X] [IsSimpleGroup X], ¬ IsMulCommutative X →
      derivedSeries (MulAut X ⧸ (MulAut.conj (G := X)).range) ℓ = ⊥) :
    OutDerivedBound.{u} := by
  refine ⟨ℓ, fun A _ _ S hN hS hnc hC x hx => ?_⟩
  haveI := hN
  haveI : Finite S := inferInstance
  let φ : A →* MulAut S := MulAut.conjNormal
  let ψ : A →* MulAut S ⧸ (MulAut.conj (G := S)).range :=
    (QuotientGroup.mk' _).comp φ
  have h1 : ψ x ∈ derivedSeries (MulAut S ⧸ (MulAut.conj (G := S)).range) ℓ :=
    map_derivedSeries_le_derivedSeries ψ ℓ (Subgroup.mem_map_of_mem ψ hx)
  rw [h S hnc] at h1
  have h2 : φ x ∈ (MulAut.conj (G := S)).range := by
    have : ψ x = 1 := by simpa using h1
    exact (QuotientGroup.eq_one_iff _).1 this
  obtain ⟨s, hs⟩ := h2
  have h3 : φ (s : A) = φ x := by
    rw [← hs]; ext y; simp [φ, MulAut.conjNormal_val]
  have h4 : x * (s : A)⁻¹ ∈ Subgroup.centralizer (S : Set A) := by
    have : φ (x * (s : A)⁻¹) = 1 := by rw [map_mul, map_inv, ← h3, mul_inv_cancel]
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have := congrArg (fun f : MulAut S => (f ⟨y, hy⟩ : A)) this
    simp [φ, MulAut.conjNormal_apply] at this
    have e2 : x * ((s : A)⁻¹ * y * s) = y * x := by
      have := congrArg (· * x) this
      simpa using this
    have key : y * x * (s : A)⁻¹ = x * (s : A)⁻¹ * y := by
      rw [← e2]; simp [mul_assoc]
    rw [← mul_assoc]; exact key
  rw [hC, Subgroup.mem_bot, mul_inv_eq_one] at h4
  rw [h4]; exact s.2

end NikolovSegal.OutDerived
