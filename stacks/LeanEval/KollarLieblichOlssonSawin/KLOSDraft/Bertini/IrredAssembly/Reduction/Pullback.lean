module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs

set_option maxSynthPendingDepth 3

/-!
# Pulling back polynomials along a linear map (coordinates)
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Bertini.Red

open MvPolynomial

variable {k : Type u} [Field k]

/-- A polynomial in the coordinates of `W` pulls back along a linear map `e : V →ₗ W` to a
polynomial in the coordinates of `V`. -/
theorem exists_poly_pullback {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (e : V →ₗ[k] W)
    (G : MvPolynomial (Fin (Module.finrank k W)) k) :
    ∃ G' : MvPolynomial (Fin (Module.finrank k V)) k,
      ∀ v : V, eval (coords v) G' = eval (coords (e v)) G := by
  classical
  let bV := Module.finBasis k V
  let bW := Module.finBasis k W
  let s : Fin (Module.finrank k W) → MvPolynomial (Fin (Module.finrank k V)) k := fun i =>
    ∑ j, C (bW.repr (e (bV j)) i) * X j
  refine ⟨bind₁ s G, fun v => ?_⟩
  have hs : ∀ i, eval (coords v) (s i) = coords (e v) i := by
    intro i
    have : e v = ∑ j, bV.repr v j • e (bV j) := by
      conv_lhs => rw [← bV.sum_repr v]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ => by rw [map_smul])
    simp [s, coords, this, map_sum, mul_comm]
    rfl
  have key : eval (coords v) (bind₁ s G) = eval (fun i => eval (coords v) (s i)) G :=
    eval₂Hom_bind₁ _ _ _ _
  rw [key, show (fun i => eval (coords v) (s i)) = coords (e v) from funext hs]

end KLOS.Bertini.Red

end
