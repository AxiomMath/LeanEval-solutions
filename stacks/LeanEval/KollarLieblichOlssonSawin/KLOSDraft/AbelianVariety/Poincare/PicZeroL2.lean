module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroSlices
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroLeray
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroBCGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroL2Coherent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroL2Support
public import StacksFrontier.AlgebraicGeometry.ProperMapping
public import StacksFrontier.AlgebraicGeometry.Cohomology.ZeroDimensionalSupport.HigherVanishing

set_option maxSynthPendingDepth 3

/-!
# C-c.2, step 2, node L2: descending cohomology and base change (decomposition)

`p₂ : X × Y ⟶ Y`, `Rⁿ := Rⁿp₂_* Q` (`Scheme.Modules.pushforward` right derived).  L2 follows from

* `higherDirectImage_isCoherent` (`Rⁿ` is coherent: proper mapping theorem, Tag 02O5);
* `higherDirectImage_support_le_zero` (L1-step-1: `Rⁿ` vanishes near every closed point outside `Z`,
  so its support is a closed set with only finitely many closed points: dimension `≤ 0`);
* `higherDirectImage_isZero_of_total` (Leray collapse with zero-dimensional support, Tag 0B3J:
  `Hⁿ(X × Y, Q) = Γ(Y, Rⁿ) = ⊕_z (Rⁿ)_z`);
* `subsingleton_fibre_of_higherDirectImage_isZero` (cohomology and base change, Tag 0BDK: if
  `Rp₂_*Q ≃ 0` then the derived fibre at every rational point, i.e. the fibre cohomology, is `0`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

namespace L2

attribute [local instance 10000] HasDerivedCategory.standard

/-- The higher direct image `Rⁿ p₂_* Q`, a sheaf of modules on `Y`. -/
def higherDirectImage {X Y : Ob L} (Q : LineBundle (X ⊗ Y)) (n : ℕ) : Y.left.Modules :=
  ((Scheme.Modules.pushforward (snd X Y).left).rightDerivedPlus n).obj Q.M

/-- **Tag 02O5**: `Rⁿp₂_*Q` is coherent for `p₂` proper (`X` proper over `L`). -/
theorem higherDirectImage_isCoherent {X Y : Ob L} [IsProper X.hom] [IsProper Y.hom]
    (Q : LineBundle (X ⊗ Y)) (n : ℕ) : (higherDirectImage Q n).IsCoherent :=
  higherDirectImage_isCoherent' Q n

/-- **Local vanishing outside `Z`** (cohomology and base change at the closed points outside `Z`,
`ProperFlatGlobalSections.exists_away_isZero_homology`): the support of `Rⁿp₂_*Q` is a closed set
of dimension `≤ 0`. -/
theorem higherDirectImage_support_le_zero [IsAlgClosed L] {X Y : Ob L} [IsProper X.hom]
    [IsProper Y.hom] (Q : LineBundle (X ⊗ Y)) (Z : Set (𝟙_ (Ob L) ⟶ Y)) (hZ : Z.Finite)
    (hout : ∀ y ∉ Z, ∀ n,
      Subsingleton (Stacks.CechKunneth.cohomologyK X.hom (Q.pullback (sliceX Y y)).M n))
    (n : ℕ) : topologicalKrullDim (SheafOfModules.supp (higherDirectImage Q n)) ≤ 0 :=
  higherDirectImage_support_le_zero' Q Z hZ hout n

/-- **Leray collapse** (Tag 0B3J + Grothendieck spectral sequence): if every `Rⁿp₂_*Q` has
zero-dimensional support and `Hⁿ(X × Y, Q) = 0` for all `n`, then every `Rⁿp₂_*Q` is zero. -/
theorem higherDirectImage_isZero_of_total [IsAlgClosed L] {X Y : Ob L} [IsProper X.hom]
    [IsProper Y.hom] (Q : LineBundle (X ⊗ Y))
    (hsupp : ∀ n, topologicalKrullDim (SheafOfModules.supp (higherDirectImage Q n)) ≤ 0)
    (htot : ∀ n, Subsingleton (Stacks.CechKunneth.cohomologyK (X ⊗ Y).hom Q.M n))
    (n : ℕ) : IsZero (higherDirectImage Q n) :=
  isZero_higherDirectImage_of_total Q (higherDirectImage_isCoherent Q) hsupp htot n

/-- **Cohomology and base change** (Tag 0BDK): if `Rⁿp₂_*Q = 0` for all `n` then the fibre
cohomology at every rational point vanishes. -/
theorem subsingleton_fibre_of_higherDirectImage_isZero [IsAlgClosed L] {X Y : Ob L}
    [IsProper X.hom] [IsProper Y.hom] (Q : LineBundle (X ⊗ Y))
    (hR : ∀ n, IsZero (higherDirectImage Q n)) (y : 𝟙_ (Ob L) ⟶ Y) (n : ℕ) :
    Subsingleton (Stacks.CechKunneth.cohomologyK X.hom (Q.pullback (sliceX Y y)).M n) :=
  subsingleton_fibre_of_higherDirectImage_isZero' Q hR y n

/-- **L2** assembled from the four steps above. -/
theorem subsingleton_fibre_of_total [IsAlgClosed L] {X Y : Ob L} [IsProper X.hom]
    [IsProper Y.hom] (Q : LineBundle (X ⊗ Y)) (Z : Set (𝟙_ (Ob L) ⟶ Y)) (hZ : Z.Finite)
    (hout : ∀ y ∉ Z, ∀ n,
      Subsingleton (Stacks.CechKunneth.cohomologyK X.hom (Q.pullback (sliceX Y y)).M n))
    (htot : ∀ n, Subsingleton (Stacks.CechKunneth.cohomologyK (X ⊗ Y).hom Q.M n))
    (y : 𝟙_ (Ob L) ⟶ Y) (n : ℕ) :
    Subsingleton (Stacks.CechKunneth.cohomologyK X.hom (Q.pullback (sliceX Y y)).M n) :=
  subsingleton_fibre_of_higherDirectImage_isZero Q
    (higherDirectImage_isZero_of_total Q (higherDirectImage_support_le_zero Q Z hZ hout) htot)
    y n

end L2

end KLOS.AV

end
