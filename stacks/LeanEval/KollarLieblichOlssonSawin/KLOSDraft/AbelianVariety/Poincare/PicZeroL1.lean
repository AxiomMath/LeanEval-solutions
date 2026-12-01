module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroL1Affine

set_option maxSynthPendingDepth 3

/-!
# L1: cohomology and base change, vanishing form (Mumford §5 Cor. 2/3)

Assembled from the Mayer–Vietoris gluing (`PicZeroL1Glue`) and the affine-base statements
(`PicZeroL1Affine`), by covering `X` with finitely many affine opens.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

/-- **L1.**  `X`, `Y` proper over an algebraically closed field `L`, `Q` a line bundle on `X × Y`.
If `H^i({x} × Y, Q) = 0` for all `i` and all rational points `x` of `X`, then
`H^n(X × Y, Q) = 0` for all `n`. -/
theorem cohomology_subsingleton_of_fibres [IsAlgClosed L] {X Y : Ob L} [IsProper X.hom]
    [IsProper Y.hom] (Q : LineBundle (X ⊗ Y))
    (h : ∀ (x : 𝟙_ (Ob L) ⟶ X) (n : ℕ),
      Subsingleton (Stacks.CechKunneth.cohomologyK Y.hom (Q.pullback (sliceY X x)).M n))
    (n : ℕ) : Subsingleton (Stacks.CechKunneth.cohomologyK (X ⊗ Y).hom Q.M n) := by
  classical
  haveI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let C := Stacks.CechKunneth.finiteAffineCover X.left
  haveI : IsSeparated (terminal.from X.left) := by
    rw [show terminal.from X.left = X.hom ≫ terminal.from (Spec (.of L)) from Subsingleton.elim _ _]
    infer_instance
  have haff : ∀ s : Finset C.I, s.Nonempty → IsAffineOpen (s.inf C.U) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simpa using C.isAffineOpen i
    | cons i s hi hs ih =>
        rw [Finset.inf_cons]
        exact (C.isAffineOpen i).inf ih
  refine subsingleton_cohomologyK_of_cohVanishOn _ _ ?_ n
  have hsup : (Finset.univ : Finset C.I).sup (fun i => (fst X Y).left ⁻¹ᵁ C.U i) = ⊤ := by
    rw [Finset.sup_univ_eq_iSup, ← Scheme.Hom.preimage_iSup, ← C.iSup_eq]
    exact Scheme.Hom.preimage_top _
  rw [← hsup]
  refine cohVanishOn_sup _ _ _ fun s _ hs => ?_
  have hinf : s.inf (fun i => (fst X Y).left ⁻¹ᵁ C.U i) = (fst X Y).left ⁻¹ᵁ s.inf C.U := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simp
    | cons i s hi hs ih =>
        rw [Finset.inf_cons, Finset.inf_cons, ih (Finset.subset_univ _), Scheme.Hom.preimage_inf]
  rw [hinf]
  exact cohVanishOn_preimage_of_fibres Q _ (haff s hs) fun x n _ => h x n

end KLOS.AV

end
