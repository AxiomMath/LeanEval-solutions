module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.Triple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.Pullback

set_option maxSynthPendingDepth 3

/-!
# Assembly of `exists_irreducible_member` from a good three-dimensional subsystem
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Red

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

theorem exists_irreducible_member_aux [CharZero k] [IsAlgClosed k] [IsIntegral X] [IsProper f]
    (V : LinSys f L) [FiniteDimensional k V] (hV : IsMobile V) (hdim : ImageDimGE 2 V)
    (G : MvPolynomial (Fin (Module.finrank k V)) k) (hG : G ≠ 0) :
    ∃ s : V, MvPolynomial.eval (coords s) G ≠ 0 ∧ IsIrreducible (locus s) := by
  haveI : Infinite k := inferInstance
  obtain ⟨V₃, hle, hrank, hmob, himg, s₀, hs₀V, hs₀, hG₀⟩ := exists_good_subspace f V hV hdim G hG
  haveI : FiniteDimensional k V₃ := Submodule.finiteDimensional_of_le hle
  obtain ⟨F₃, hF₃, hgen⟩ := bertini_irreducible_dim3 f V₃ hrank hmob himg
  let ι : V₃ →ₗ[k] V := Submodule.inclusion hle
  obtain ⟨G₃, hG₃⟩ := exists_poly_pullback ι G
  have hG₃ne : G₃ ≠ 0 := by
    intro h0
    have := hG₃ ⟨s₀, hs₀⟩
    rw [h0, map_zero] at this
    exact hG₀ this.symm
  have hprod : F₃ * G₃ ≠ 0 := mul_ne_zero hF₃ hG₃ne
  obtain ⟨c, hc⟩ : ∃ c : Fin (Module.finrank k V₃) → k, MvPolynomial.eval c (F₃ * G₃) ≠ 0 := by
    by_contra hcon
    exact hprod (MvPolynomial.funext fun c => by simpa using not_not.mp (not_exists.mp hcon c))
  rw [map_mul] at hc
  let s' : V₃ := (Module.finBasis k V₃).equivFun.symm c
  have hcoords : coords s' = c := by
    funext i
    simp [coords, s', Finsupp.single_apply]
  rw [← hcoords] at hc
  refine ⟨ι s', ?_, ?_⟩
  · rw [← hG₃ s']
    exact right_ne_zero_of_mul hc
  · exact hgen s' (left_ne_zero_of_mul hc)

end KLOS.Bertini.Red

end
