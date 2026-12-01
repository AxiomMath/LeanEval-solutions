module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroL1Glue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroSlices
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroL1Ring
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroL1AffineAux

set_option maxSynthPendingDepth 3

/-!
# L1, step 2b: vanishing over the preimage of an affine open (geometric translation)

Everything here is a statement about the family `p₁ : X ⊗ Y ⟶ X` of a line bundle `Q`, with
fibres at rational points `sliceY X x : Y ⟶ X ⊗ Y`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

/-- **S-B (vanishing over the preimage of an affine open, from the fibres at rational points).**
`V = Spec A ⊂ X` affine open (`A` a f.g. `L`-algebra, so closed points have residue field `L`).
If the fibres `{x} × Y` at the rational points `x ∈ V` have no cohomology of `Q`, then `Q` has no
cohomology over `p₁⁻¹ V`.

Route (cost MEDIUM-HIGH, ~400 lines of translation, then `isZero_rightDerived_of_closed_fibres`):
1. `Hⁿ(p₁⁻¹V, Q)` is `Hⁿ` of the open subscheme `Z = p₁⁻¹V` of `Q|_Z`
   (`Stacks.Cohomology.SchemeOpenRestriction.hfunctorRestrictNatIso`, Tag 01E1, and
   `Stacks.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup`).
2. `Z ⟶ V ≅ Spec Γ(V)` is proper (base change of `Y ⟶ Spec L`: `Z = V ×_L Y`), `Q|_Z` is
   invertible hence coherent, flat over `Γ(V)` (`Z` flat over `V`).
3. Every maximal ideal `𝔪` of `Γ(V)` has residue field `L` (Nullstellensatz, `L = L̄`) and
   corresponds to a rational point `x ∈ V`; its fibre square is `Y` with `gp = sliceY X x` and
   `Zp = Y`, `moduleGlobalSections Y` rightDerived of `gp^*Q` is `cohomologyK` of
   `Q.pullback (sliceY X x)` (`Stacks.CechKunneth.cohomologyK`).
4. Apply `isZero_rightDerived_of_closed_fibres` (`PicZeroL1Ring.lean`). -/
theorem cohVanishOn_preimage_of_fibres [IsAlgClosed L] {X Y : Ob L} [IsProper X.hom]
    [IsProper Y.hom] (Q : LineBundle (X ⊗ Y)) (V : X.left.Opens) (hV : IsAffineOpen V)
    (h : ∀ (x : 𝟙_ (Ob L) ⟶ X) (n : ℕ), Set.range x.left ⊆ V →
      Subsingleton (Stacks.CechKunneth.cohomologyK Y.hom (Q.pullback (sliceY X x)).M n)) :
    CohVanishOn Q.M ((fst X Y).left ⁻¹ᵁ V) :=
  cohVanishOn_preimage_of_fibres' Q V hV h

end KLOS.AV

end
