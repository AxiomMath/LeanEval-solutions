module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingFG

set_option maxSynthPendingDepth 3

/-!
# Projective normality (KLOS EF-14)

The section ring of an ample divisor is finitely generated (Serre), and for a finitely generated
graded algebra a suitable Veronese subring, and all its further Veronese subrings, are generated in
degree one.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable (κ : Type u) [Field κ] [Algebra κ X.functionField]

/-- EF-14 (projective normality of high multiples): the same statement as
`KLOS.exists_generatedInDegreeOne` in `Package.lean`. -/
theorem exists_generatedInDegreeOne (hX : GoodVariety X κ) {D : Div X} (hD : IsBasisAmple X D) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ k : ℕ, 1 ≤ k → GeneratedInDegreeOne κ ((k * d₀) • D) := by
  obtain ⟨gens, hgens, hgen⟩ := exists_finite_generators κ hX hD
  have h0 : L κ ((0 : ℕ) • D) = 1 := by
    ext f
    rw [Submodule.mem_one]
    have hc := hX.const f
    haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
    have : f ∈ L κ ((0 : ℕ) • D) ↔ (Div.IsEffective (divisorOf f) ∨ f = 0) := by
      rw [mem_L κ hX.const, zero_smul, add_zero]; exact or_comm
    rw [this, hc]
    exact Iff.rfl
  have hmul : ∀ i j : ℕ, L κ (i • D) * L κ (j • D) ≤ L κ ((i + j) • D) := by
    intro i j
    rw [Submodule.mul_le]
    intro x hx y hy
    have := mul_mem_L κ hx hy
    rwa [← add_smul] at this
  obtain ⟨d₀, hd₀, h⟩ := exists_veronese_generated (fun m => L κ (m • D)) h0 hmul gens
    (fun p hp => (hgens p hp).1) (fun p hp => (hgens p hp).2) hgen
  refine ⟨d₀, hd₀, fun k hk m => ?_⟩
  have := h k hk m
  rw [one_smul, ← mul_smul]
  exact this

end KLOS

end
