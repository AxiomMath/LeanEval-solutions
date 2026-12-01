module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDmInduction

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Rational points of `Spec k[x][X]` and the chart `chartR` -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Ji

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

/-- A `k`-point of `Spec k[x₁,…,xₙ][X]` over the point `a` of `Spec k[x₁,…,xₙ]` maps under `chartR`
to the chart point with coordinates `Fin.cons t₀ a`, where `t₀` is the image of `X`. -/
theorem exists_chartR_pt {n : ℕ} (a : Fin n → k)
    (p : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (Polynomial (MvPolynomial (Fin n) k))))
    (hp : p ≫ specPr (MvPolynomial (Fin n) k) = Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))) :
    ∃ t₀ : k, p ≫ chartR k n = ptOfCoords (Fin.cons t₀ a : Fin (n + 1) → k) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective p
  have h1 : CommRingCat.ofHom (algebraMap (MvPolynomial (Fin n) k) (Polynomial (MvPolynomial (Fin n) k)))
      ≫ φ = CommRingCat.ofHom (MvPolynomial.eval a) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    exact hp
  have h2 : ∀ q : MvPolynomial (Fin n) k, φ.hom (Polynomial.C q) = MvPolynomial.eval a q := by
    intro q
    exact congrArg (fun f => f.hom q) h1
  refine ⟨φ.hom Polynomial.X, ?_⟩
  unfold chartR chartOf ptOfCoords
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_))
  · have := h2 (MvPolynomial.C r)
    have e : (eR k n) (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      simp [eR, MvPolynomial.finSuccEquiv_apply]
    simpa [e] using this
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [eR, MvPolynomial.finSuccEquiv_X_zero]
    · simpa [eR, MvPolynomial.finSuccEquiv_X_succ] using h2 (MvPolynomial.X i)

end KLOS.Descent

end
