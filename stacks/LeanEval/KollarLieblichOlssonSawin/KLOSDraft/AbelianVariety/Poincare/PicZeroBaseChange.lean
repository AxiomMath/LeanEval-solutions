module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroSlices
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroL2
public import StacksFrontier.AlgebraicGeometry.Cohomology.CechKunneth.KunnethFormula

set_option maxSynthPendingDepth 3

/-!
# C-c.2, step 2: cohomology and base change for line bundles on `X × Y` (Mumford §5 Cor. 2/3)

Three sorried library facts, in terms of `Stacks.CechKunneth.cohomologyK` (the `L`-vector space
`Hⁿ(X, ℱ)`), used by `exists_eq_translate_sub` (`PicZeroApp.lean`).  Notation: for rational points
`x : 𝟙_ ⟶ X`, `y : 𝟙_ ⟶ Y`, the slices are `ιX y = (𝟙, y) : X ⟶ X ⊗ Y` (the fibre `X × {y}` of
`p₂`) and `ιY x = (x, 𝟙) : Y ⟶ X ⊗ Y` (the fibre `{x} × Y` of `p₁`).

* `cohomology_subsingleton_of_fibres` (L1): if all fibres of `p₁` over rational points have no
  cohomology then neither does `X × Y`.
* `cohomology_subsingleton_fibre_of_total` (L2): if `H^*(X × Y, Q) = 0` and the fibres of `p₂`
  over all rational points outside a *finite* set have no cohomology, then no fibre has any.
* `cohomology_zero_nontrivial_of_cls_eq_zero` (L3): `H⁰(X, 𝒪) ≠ 0` for a trivial line bundle.

See the docstrings for the proof routes in StacksDraft.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

/-- **L2 (cohomology and base change, descending form; Mumford §5 + Leray).**  `X`, `Y` proper over
an algebraically closed field `L`, `Q` a line bundle on `X × Y`, `Z` a finite set of rational
points of `Y`.  If the fibres `X × {y}` have no cohomology of `Q` for rational `y ∉ Z`, and
`H^n(X × Y, Q) = 0` for all `n`, then every fibre `X × {y}`, `y` rational, has no cohomology.

Route (cost: VERY HIGH, ~1500+ lines): `R^j p₂_* Q` is coherent (`AlgebraicGeometry.ProperMapping`)
and, by the L1-step-1 (`exists_away_isZero_homology` at every closed point outside `Z`), vanishes
outside the finite set `Z` of closed points.  Zero-dimensional support
(`StacksDraft/AlgebraicGeometry/Cohomology/ZeroDimensionalSupport/{HigherVanishing,Vanishing}.lean`,
`Hⁱ(Y, F) = 0` for `i > 0`, `H⁰(Y, F) = ⨁ F_z`) collapses the Leray spectral sequence
(`Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Leray.lean`,
`GrothendieckSpectralSequenceFunctorial`): `H^n(X × Y, Q) = ⨁_{z∈Z} (R^n p₂_*Q)_z`.  Hence all
stalks of `R^n p₂_* Q` vanish, i.e. `Rp₂_*Q ≃ 0`, and the derived fibre of the perfect complex
`Rp₂_*Q` at any rational `y` (cohomology and base change, Tag 0BDK; local Čech model
`baseAlternatingCechComplex` over an affine neighbourhood of `y`, via
`finrank_derivedFibreHomology`/`isPerfect_Q_baseAlternatingCechComplex`) is `0`, and that derived
fibre is the Čech complex of the fibre.

Alternative route avoiding Leray: choose an affine open `V₁ ⊇ Z` (`Y` projective) and affines
`V_i ⊆ Y ∖ Z`; by L1-step-1 the perfect complexes `RΓ(X × V_I, Q)` vanish for `I ∌ 1`, so
`RΓ(X × Y, Q) = RΓ(X × V₁, Q)` (Čech double complex), and the perfect complex over `A₁ = Γ(V₁)`
is acyclic, so its derived fibre at each `y ∈ V₁` vanishes. -/
theorem cohomology_subsingleton_fibre_of_total [IsAlgClosed L] {X Y : Ob L} [IsProper X.hom]
    [IsProper Y.hom] (Q : LineBundle (X ⊗ Y)) (Z : Set (𝟙_ (Ob L) ⟶ Y)) (hZ : Z.Finite)
    (hout : ∀ y ∉ Z, ∀ n,
      Subsingleton (Stacks.CechKunneth.cohomologyK X.hom (Q.pullback (sliceX Y y)).M n))
    (htot : ∀ n, Subsingleton (Stacks.CechKunneth.cohomologyK (X ⊗ Y).hom Q.M n))
    (y : 𝟙_ (Ob L) ⟶ Y) (n : ℕ) :
    Subsingleton (Stacks.CechKunneth.cohomologyK X.hom (Q.pullback (sliceX Y y)).M n) :=
  L2.subsingleton_fibre_of_total Q Z hZ hout htot y n

/-- **L3.** The trivial line bundle on a nonempty scheme has nonzero `H⁰` (proved). -/
theorem cohomology_zero_nontrivial_of_cls_eq_zero {X : Ob L} (hX : Nonempty X.left)
    (R : LineBundle X) (hR : R.cls = 0) :
    Nontrivial (Stacks.CechKunneth.cohomologyK X.hom R.M 0) := by
  have hT := (Stacks.SheafOfModules.picardClass_eq_zero_iff X.left.presheaf X.left.ringCatIsSheaf R.M R.inv).1 hR
  obtain ⟨e⟩ := hT
  have h3 : Nontrivial ((SheafOfModules.evaluation X.left.ringCatSheaf (op ⊤)).obj (SheafOfModules.unit _)) := by
    show Nontrivial (X.left.presheaf.obj (op ⊤))
    haveI : Nonempty (⊤ : X.left.Opens) := ⟨⟨hX.some, trivial⟩⟩
    exact AlgebraicGeometry.Scheme.component_nontrivial X.left (⊤ : X.left.Opens)
  have h4 : Nontrivial ((SheafOfModules.evaluation X.left.ringCatSheaf (op ⊤)).obj R.M) :=
    @Equiv.nontrivial _ _ (((SheafOfModules.evaluation X.left.ringCatSheaf (op ⊤)).mapIso e).toLinearEquiv.toEquiv) h3
  have e5 := ((SheafOfModules.evaluation X.left.ringCatSheaf (op ⊤)).rightDerivedZeroIsoSelf.app R.M)
  exact @Equiv.nontrivial _ _ (e5.toLinearEquiv.toEquiv) h4


end KLOS.AV

end
