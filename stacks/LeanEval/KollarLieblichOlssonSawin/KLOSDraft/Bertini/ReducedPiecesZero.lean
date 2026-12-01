module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedPiecesIdeal
public import StacksFrontier.RingTheory.GeometricallyIntegral.FibreLocusSchemeBridge

set_option maxSynthPendingDepth 3

/-!
# Piece P5: geometric reducedness of the hyperplane section from its affine pieces
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.ProjectiveFromSections

universe u

namespace KLOS

variable {k : Type u} [Field k] {N : ℕ} {Z : Scheme.{u}} {L : Z.Modules}

/-- **Geometric reducedness is local on the source**, for a jointly surjective family of open
immersions. (The reverse direction of the private
`AlgebraicGeometry.geometricallyReduced_iff_forall_openCover` of
`StacksDraft/AlgebraicGeometry/MoreMorphisms/ReducedFibre/OpenLocus.lean`, with the same proof.) -/
theorem geometricallyReduced_of_openImmersions {X Y : Scheme.{u}} (g : X ⟶ Y) {ι : Type u}
    (U : ι → Scheme.{u}) (φ : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (φ i)]
    (hcov : ∀ x, ∃ i y, φ i y = x) (h : ∀ i, GeometricallyReduced (φ i ≫ g)) :
    GeometricallyReduced g := by
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers ι U φ hcov
  simp only [geometricallyReduced_iff, geometrically_iff_of_isClosedUnderIsomorphisms] at h ⊢
  intro K _ y
  have : ∀ i, IsReduced ((𝒰.pullback₂ (Limits.pullback.fst g y)).X i) := fun i =>
    ObjectProperty.prop_of_iso IsReduced (Limits.pullbackRightPullbackFstIso g y (φ i)).symm
      (h i K y)
  exact IsReduced.of_openCover _ (𝒰.pullback₂ (Limits.pullback.fst g y))

/-- On an affine open `V`, `V ↪ Z → Spec k` is `Spec` of the structure map `k → Γ(Z, V)`. -/
theorem fromSpec_comp_eq_specMap (f : Z ⟶ Spec (.of k)) {V : Z.Opens} (hV : IsAffineOpen V) :
    hV.fromSpec ≫ f = Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V (by simp)) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV (by simp),
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]

variable [Stacks.Ample.IsInvertibleModule Z L]

/-- **P5.** The hyperplane section is geometrically reduced if its restrictions to the pieces are.
(`GeometricallyReduced` is local at the source; on `V` the zero scheme of `∑ ℓᵢ sᵢ` is
`Spec (Γ(Z,V)/(∑ ℓᵢ gᵢ))` over `k`.) -/
theorem geometricallyReduced_zeroScheme_of_pieces (f : Z ⟶ Spec (.of k))
    [SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property L]
    (s : Fin (N + 1) → Γ(L, ⊤)) {𝒜 : Type u} (V : 𝒜 → Z.Opens) (j : 𝒜 → Fin (N + 1))
    (hV : ∀ a, V a ≤ nvCover s (j a)) (hVa : ∀ a, IsAffineOpen (V a)) (hcov : ⨆ a, V a = ⊤)
    (ℓ : Fin (N + 1) → k)
    (h : ∀ a, Algebra.IsGeometricallyReduced k
      (PieceRing f (V a) ⧸ Ideal.span {hyperplaneElement k (pieceRatio f s (j a) (hV a)) ℓ})) :
    GeometricallyReduced ((zeroScheme Z L (hyperplaneSection f s ℓ)).subschemeι ≫ f) := by
  set I := zeroScheme Z L (hyperplaneSection f s ℓ)
  have : ∀ a, IsOpenImmersion (I.subschemeCover.f ⟨V a, hVa a⟩) := fun a =>
    I.subschemeCover.map_prop ⟨V a, hVa a⟩
  -- the pieces `Spec (Γ(Z, V a) ⧸ I(V a))` of the zero scheme cover it
  refine geometricallyReduced_of_openImmersions _
    (fun a => Spec (I.subschemeCover.X ⟨V a, hVa a⟩)) (fun a => I.subschemeCover.f ⟨V a, hVa a⟩)
    ?_ ?_
  · intro x
    obtain ⟨a, ha⟩ : ∃ a, I.subschemeι x ∈ V a := by
      have : I.subschemeι x ∈ (⨆ a, V a) := hcov ▸ trivial
      simpa [TopologicalSpace.Opens.mem_iSup] using this
    have hx : x ∈ (I.subschemeCover.f ⟨V a, hVa a⟩).opensRange := by
      rw [Scheme.IdealSheafData.opensRange_subschemeCover_map]; exact ha
    obtain ⟨y, hy⟩ := hx
    exact ⟨a, y, hy⟩
  · intro a
    have ha := h a
    -- by P0, `Γ(Z, V a) ⧸ I(V a)` is the quotient in the hypothesis
    rw [← zeroScheme_ideal_eq_span f s (j a) (hV a) (hVa a) ℓ] at ha
    let J : Ideal (PieceRing f (V a)) := I.ideal ⟨V a, hVa a⟩
    let Q := PieceRing f (V a) ⧸ J
    have heq : I.subschemeCover.f ⟨V a, hVa a⟩ ≫ I.subschemeι ≫ f =
        Spec.map (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (V a) (by simp)) ≫
          CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal ⟨V a, hVa a⟩))) := by
      rw [← Category.assoc, Scheme.IdealSheafData.subschemeCover_map_subschemeι,
        Scheme.IdealSheafData.glueDataObjι_ι]
      refine (Category.assoc _ _ _).trans ?_
      rw [fromSpec_comp_eq_specMap f (⟨V a, hVa a⟩ : Z.affineOpens).2]
      exact (Spec.map_comp _ _).symm
    rw [heq]
    exact (geometricallyReduced_algebraMap_iff_isGeometricallyReduced k Q).2 ha

end KLOS

end
