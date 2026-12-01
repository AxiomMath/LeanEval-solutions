module

public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Facts

set_option maxSynthPendingDepth 3

/-!
# The restriction of `φ_{(L,s)}` to a chart as a morphism to affine space (helpers for `GFD`)

For a generating family `s₀..sₙ` on `Y` and `V = Y_{sᵢ}`, the restriction of the morphism to the
polynomial model `Proj k[T₀..Tₙ]` factors through the open immersion `Spec k[Y_j : j ≠ i] ⟶ Proj`
(the `i`-th standard chart), via the morphism `V ⟶ Spec k[Y_j]` of the ring map `chartPullback`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Stacks.ProjectiveFromSections
  Stacks.ProjectiveSpaceChartRatio Stacks.AlgebraicGeometry.ProjPolyChart
  Stacks.AlgebraicGeometry.ProjBaseChange

universe u

namespace KLOS.Ji.GFD

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

section Chart

variable {k : Type u} [Field k] {n : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
  [Stacks.Ample.IsInvertibleModule Y L] (s : Fin (n + 1) → Γ(L, ⊤))
  (hs : GeneratesStalks s) (f : Y ⟶ Spec (.of k)) (i : Fin (n + 1))

/-- The restriction of `φ_s` to the chart `Y_{sᵢ}`, as a morphism to `Spec k[Y_j : j ≠ i]`. -/
def chartMor : (nvCover s i).toScheme ⟶
    Spec (CommRingCat.of (MvPolynomial {j : Fin (n + 1) // j ≠ i} k)) :=
  (nvCover s i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (chartPullback s hs f i))

variable (k n) in
/-- The open immersion `Spec k[Y_j : j ≠ i] ⟶ Proj k[T₀..Tₙ]` onto `D₊(Tᵢ)`. -/
def chartOpen : Spec (CommRingCat.of (MvPolynomial {j : Fin (n + 1) // j ≠ i} k)) ⟶
    AlgebraicGeometry.Proj (polyGrading k n) :=
  Spec.map (CommRingCat.ofHom (chartEquiv k n i).symm.toRingHom) ≫
    AlgebraicGeometry.Proj.awayι (polyGrading k n) (MvPolynomial.X i) (X_mem_one k n i) Nat.one_pos

instance : IsIso (Spec.map (CommRingCat.ofHom (chartEquiv k n i).symm.toRingHom)) := by
  haveI : IsIso (CommRingCat.ofHom (chartEquiv k n i).symm.toRingHom) :=
    inferInstanceAs (IsIso (RingEquiv.toCommRingCatIso (chartEquiv k n i).symm).hom)
  infer_instance

instance : IsOpenImmersion (chartOpen k n i) := by
  unfold chartOpen
  infer_instance

theorem chart_square :
    chartMor s hs f i ≫ chartOpen k n i = (nvCover s i).ι ≫ toPolynomialModel s hs f := by
  have key : CommRingCat.ofHom (chartEquiv k n i).symm.toRingHom ≫
      CommRingCat.ofHom (chartPullback s hs f i) =
      AlgebraicGeometry.Proj.awayToSection (polyGrading k n) (MvPolynomial.X i) ≫
        (toPolynomialModel s hs f).appLE
          (AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)) (nvCover s i)
          (nvCover_le_preimage_basicOpen_toPolynomialModel s hs f i) := by
    ext x
    have hx : chartHom k n i ((chartEquiv k n i).symm x) = x := by
      rw [← chartEquiv_apply]; exact (chartEquiv k n i).apply_symm_apply x
    simp [chartPullback, hx]
  unfold chartMor chartOpen
  have e1 : Spec.map (CommRingCat.ofHom (chartPullback s hs f i)) ≫
      Spec.map (CommRingCat.ofHom (chartEquiv k n i).symm.toRingHom) =
      Spec.map ((toPolynomialModel s hs f).appLE
          (AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)) (nvCover s i)
          (nvCover_le_preimage_basicOpen_toPolynomialModel s hs f i)) ≫
        Spec.map (AlgebraicGeometry.Proj.awayToSection (polyGrading k n) (MvPolynomial.X i)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, key]
  have e2 := Scheme.Opens.toSpecΓ_SpecMap_appLE (toPolynomialModel s hs f)
    (AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)) (nvCover s i)
    (nvCover_le_preimage_basicOpen_toPolynomialModel s hs f i)
  have e4 : (AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)).toSpecΓ ≫
      Spec.map (AlgebraicGeometry.Proj.awayToSection (polyGrading k n) (MvPolynomial.X i)) ≫
      AlgebraicGeometry.Proj.awayι (polyGrading k n) (MvPolynomial.X i) (X_mem_one k n i)
        Nat.one_pos = (AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)).ι := by
    rw [← Category.assoc]
    have h1 := AlgebraicGeometry.Proj.basicOpenIsoSpec_hom (polyGrading k n) (MvPolynomial.X i)
      (X_mem_one k n i) Nat.one_pos
    unfold AlgebraicGeometry.Proj.awayι
    rw [← Category.assoc]
    have h2 : (AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)).toSpecΓ ≫
        Spec.map (AlgebraicGeometry.Proj.awayToSection (polyGrading k n) (MvPolynomial.X i)) =
        (AlgebraicGeometry.Proj.basicOpenIsoSpec (polyGrading k n) (MvPolynomial.X i)
          (X_mem_one k n i) Nat.one_pos).hom := by rw [h1]; rfl
    rw [h2, Iso.hom_inv_id, Category.id_comp]
  have e1' := reassoc_of% e1
  calc (nvCover s i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (chartPullback s hs f i)) ≫
        Spec.map (CommRingCat.ofHom (chartEquiv k n i).symm.toRingHom) ≫
        AlgebraicGeometry.Proj.awayι (polyGrading k n) (MvPolynomial.X i) (X_mem_one k n i)
          Nat.one_pos
      = (nvCover s i).toSpecΓ ≫ Spec.map ((toPolynomialModel s hs f).appLE
          (AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)) (nvCover s i)
          (nvCover_le_preimage_basicOpen_toPolynomialModel s hs f i)) ≫
          Spec.map (AlgebraicGeometry.Proj.awayToSection (polyGrading k n) (MvPolynomial.X i)) ≫
          AlgebraicGeometry.Proj.awayι (polyGrading k n) (MvPolynomial.X i) (X_mem_one k n i)
            Nat.one_pos := by rw [e1']
    _ = ((nvCover s i).toSpecΓ ≫ Spec.map ((toPolynomialModel s hs f).appLE
          (AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)) (nvCover s i)
          (nvCover_le_preimage_basicOpen_toPolynomialModel s hs f i))) ≫
          Spec.map (AlgebraicGeometry.Proj.awayToSection (polyGrading k n) (MvPolynomial.X i)) ≫
          AlgebraicGeometry.Proj.awayι (polyGrading k n) (MvPolynomial.X i) (X_mem_one k n i)
            Nat.one_pos := by rw [Category.assoc]
    _ = ((toPolynomialModel s hs f).resLE
          (AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)) (nvCover s i)
          (nvCover_le_preimage_basicOpen_toPolynomialModel s hs f i) ≫
          (AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)).toSpecΓ) ≫
          Spec.map (AlgebraicGeometry.Proj.awayToSection (polyGrading k n) (MvPolynomial.X i)) ≫
          AlgebraicGeometry.Proj.awayι (polyGrading k n) (MvPolynomial.X i) (X_mem_one k n i)
            Nat.one_pos := by rw [e2]
    _ = (toPolynomialModel s hs f).resLE
          (AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)) (nvCover s i)
          (nvCover_le_preimage_basicOpen_toPolynomialModel s hs f i) ≫
          (AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)).ι := by
      rw [Category.assoc, e4]
    _ = (nvCover s i).ι ≫ toPolynomialModel s hs f := Scheme.Hom.resLE_comp_ι _ _

/-- The index map `{j ≠ i} ⟶ {j ≠ castSucc i}` of the projection chart. -/
def chartIdx {n : ℕ} (i : Fin (n + 1)) :
    {j : Fin (n + 1) // j ≠ i} → {j : Fin (n + 2) // j ≠ Fin.castSucc i} :=
  fun j => ⟨Fin.castSucc j.1, fun h => j.2 (Fin.castSucc_injective _ h)⟩



end Chart

section Proj

variable {k : Type u} [Field k] {n : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
  [Stacks.Ample.IsInvertibleModule Y L] (s : Fin (n + 2) → Γ(L, ⊤))
  (hs : GeneratesStalks s) (ht : GeneratesStalks (fun j : Fin (n + 1) => s j.castSucc))
  (f : Y ⟶ Spec (.of k)) (i : Fin (n + 1))

/-- The charts of `φ_s` and of `φ_{s ∘ castSucc}` are compatible: `k[Y_j : j ≠ i] ⊆ k[Y_j : j ≠ i']`. -/
theorem chartPullback_rename :
    (chartPullback s hs f (Fin.castSucc i)).comp
        (MvPolynomial.rename (chartIdx i) : MvPolynomial {j : Fin (n + 1) // j ≠ i} k →ₐ[k]
          MvPolynomial {j : Fin (n + 2) // j ≠ Fin.castSucc i} k).toRingHom =
      chartPullback (fun j : Fin (n + 1) => s j.castSucc) ht f i := by
  rw [chartPullback_eq s hs f (Fin.castSucc i),
    chartPullback_eq (fun j : Fin (n + 1) => s j.castSucc) ht f i]
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
  · simp [chartBaseHom]
  · simp [chartIdx]; rfl

end Proj

end KLOS.Ji.GFD

end
