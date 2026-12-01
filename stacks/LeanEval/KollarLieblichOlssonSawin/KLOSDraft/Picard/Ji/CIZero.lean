module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelCart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.SingLocus

set_option maxSynthPendingDepth 3

/-!
# Base case of the complete-intersection induction

Base case `j = 0` of the complete-intersection induction (`CIGood`) in Ji's theorem: for
projective `NPVar X`, the invariant `CIGood f n xs 0 Set.univ` holds. Along the way: restriction
of a Cartier divisor along the identity is the identity, and the identity map is Lefschetz-good.

## Main results
* `KLOS.Ji.CIA.restrictDiv_id` : `restrictDiv (𝟙 X) D = D` for Cartier `D`.
* `KLOS.Ji.CIA.lefschetzGoodAux_id` : `LefschetzGoodAux (𝟙 X)`.
* `KLOS.Ji.CIA.ciGood_zero` : `CIGood f n xs 0 Set.univ`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.CIA

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

theorem restrictDiv_id (D : Div X) (hC : ∀ w : CodimOne X, IsCartierAt D w.1) :
    restrictDiv (𝟙 X) D = D := by
  funext w
  have hex : ∃ g : X.presheaf.stalk ((𝟙 X : X ⟶ X) (genericPoint X)), IsUnit g ∧
      ∀ y : CodimOne X, (𝟙 X : X ⟶ X) w.1 ∈ closure {y.1} → X.ord (stalkToFunctionField _ g) y.1 = D y := by
    obtain ⟨g, hg0, hg⟩ := hC w
    refine ⟨g, isUnit_iff_ne_zero.2 hg0, fun y hy => ?_⟩
    have := hg y hy
    convert this using 2
    simp [stalkToFunctionField]
    rfl
  unfold restrictDiv
  rw [dif_pos hex]
  have h2 := hex.choose_spec.2 w (subset_closure rfl)
  convert h2 using 2
  simp [stalkToFunctionField]
  rfl

theorem lefschetzGoodAux_id (hX : NPVar X k f) : LefschetzGoodAux (𝟙 X) := by
  haveI := isNormal_of_isNormalScheme hX.normal
  refine ⟨hX.normal, fun D hD _ => ?_⟩
  have hC : ∀ w : CodimOne X, IsCartierAt D w.1 := fun w =>
    isCartierAt_of_isRegPt hD (isRegPt_of_coheight_le_one w.2.le)
  refine ⟨fun w => by simpa using hC w, fun hp => ⟨1, one_pos, ?_⟩⟩
  rw [restrictDiv_id D hC] at hp
  simpa using hp

/-- **Base case.**  `Z₀ = X`. -/
theorem ciGood_zero (hX : NPVar X k f) (n : ℕ) (hn : topologicalKrullDim X = n)
    (xs : Finset (CodimOne X)) : CIGood f n xs 0 (Set.univ : Set X) := by
  haveI := isNormal_of_isNormalScheme hX.normal
  haveI := hX.irreducible
  haveI := locallyOfFiniteType_of_isProjectiveHom hX.proj
  have hu : topologicalKrullDim (Set.univ : Set X) = topologicalKrullDim X :=
    (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq
  refine ⟨⟨isClosed_univ, IrreducibleSpace.isIrreducible_univ X, ?_, ?_, ?_⟩, ?_⟩
  · rw [hu, hn]; simp
  · intro p _ hnr
    by_contra h
    exact hnr (isRegPt_of_coheight_le_one (by
      have : coheight p < 2 := not_le.1 (by exact_mod_cast h)
      exact (ENat.lt_add_one_iff (by simp)).1 (by rw [one_add_one_eq_two]; exact this)))
  · intro x _
    rw [Set.inter_univ]
    refine ⟨⟨x.1, subset_closure rfl⟩, isIrreducible_singleton.closure, ?_⟩
    rw [hu]
    have h1 := KLOS.Bertini.CM.dim_closure_add_coheight f x.1
    rw [x.2] at h1
    have : topologicalKrullDim ↥(closure {x.1} : Set X) =
        topologicalKrullDim (closure {x.1} : Set X) := rfl
    simpa using h1
  · refine ⟨X, hX.isIntegral, hX.isLocallyNoetherian, 𝟙 X, inferInstance, Set.range_id, ?_,
    lefschetzGoodAux_id hX⟩
    rw [Category.id_comp]; exact hX

end KLOS.Ji.CIA

end
