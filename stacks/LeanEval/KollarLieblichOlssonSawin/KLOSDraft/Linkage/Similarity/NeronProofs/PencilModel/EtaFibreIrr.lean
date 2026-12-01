module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Sigma
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Base
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
public import Mathlib.AlgebraicGeometry.Fiber

set_option maxSynthPendingDepth 3

/-!
# Helper lemmas for the irreducibility of the fibre of `W ⟶ S` over a base point
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.EtaIrr

/-- Points of a pullback square lift. -/
theorem exists_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback fst snd f g) (x : X) (y : Y) (hxy : f x = g y) :
    ∃ z, fst z = x ∧ snd z = y := by
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x y hxy
  refine ⟨h.isoPullback.inv z, ?_, ?_⟩
  · rw [← hz1, ← Scheme.Hom.comp_apply]; simp
  · rw [← hz2, ← Scheme.Hom.comp_apply]; simp

/-- The fibre of `𝔸¹_S ⟶ S` over a point is irreducible. -/
theorem isIrreducible_fibre_line (S : Scheme.{u}) (x : S) :
    IsIrreducible ((𝔸(PUnit.{u+1}; S) ↘ S) ⁻¹' {x}) := by
  have hP := AffineSpace.isPullback_map (n := PUnit.{u+1}) (S.fromSpecResidueField x)
  have hirr : IrreducibleSpace 𝔸(PUnit.{u+1}; Spec (S.residueField x)) := by
    haveI : IrreducibleSpace (Spec (CommRingCat.of (MvPolynomial PUnit.{u+1} (S.residueField x)))) :=
      inferInstance
    exact (Scheme.homeoOfIso (AffineSpace.SpecIso PUnit.{u+1} (.of (S.residueField x))).symm).surjective.irreducibleSpace
      (Scheme.homeoOfIso _).continuous
  have : (𝔸(PUnit.{u+1}; S) ↘ S) ⁻¹' {x} =
      Set.range (AffineSpace.map PUnit.{u+1} (S.fromSpecResidueField x)) := by
    ext y
    constructor
    · intro hy
      let s0 : Spec (S.residueField x) := IsLocalRing.closedPoint (S.residueField x)
      have hs0 := Scheme.fromSpecResidueField_apply x s0
      obtain ⟨z, hz, -⟩ := exists_of_isPullback hP y s0 (hy.trans hs0.symm)
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      show (𝔸(PUnit.{u+1}; S) ↘ S) (AffineSpace.map PUnit.{u+1} (S.fromSpecResidueField x) z) = x
      rw [← Scheme.Hom.comp_apply, hP.w, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  rw [this, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ (Scheme.Hom.continuous _).continuousOn

/-- Every point of `𝔸¹_K` and every point of `S` lie under a common point of `𝔸¹_S`. -/
theorem exists_line_pt {S : Scheme.{u}} {K : Type u} [Field K] (gS : S ⟶ Spec (.of K)) (x : S)
    (q : 𝔸(PUnit.{u+1}; Spec (.of K))) :
    ∃ a : 𝔸(PUnit.{u+1}; S), (𝔸(PUnit.{u+1}; S) ↘ S) a = x ∧
      AffineSpace.map PUnit.{u+1} gS a = q := by
  obtain ⟨z, hz1, hz2⟩ := exists_of_isPullback (AffineSpace.isPullback_map (n := PUnit.{u+1}) gS) q x
    (Subsingleton.elim _ _)
  exact ⟨z, hz2, hz1⟩

open KLOS.Lsim in
theorem zeroSetOf_resSec {W X : Scheme.{u}} (ι : W ⟶ X) (M : X.Modules)
    (s : Γ(M, ⊤)) :
    zeroSetOf ((Scheme.Modules.pullback ι).obj M) (resSec ι M s) = ι ⁻¹' zeroSetOf M s := by
  have e : pullbackGlobalSections ι M s = resSec ι M s :=
    Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection ι M s
  unfold zeroSetOf
  rw [← e, Set.preimage_compl,
    Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections ι M s]

open KLOS.Lsim in
/-- The underlying set of the zero scheme of a section is its zero set. -/
theorem range_zeroScheme_subschemeι {S : Scheme.{u}} (L : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (s : Γ(L, ⊤)) :
    Set.range (Stacks.Chow.zeroSchemeOfSection S L s).subschemeι = zeroSetOf L s := by
  rw [zeroSetOf_eq_supportSet']
  ext x
  rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
  exact Iff.of_eq (congrArg (x ∈ ·) (Stacks.Chow.zeroSchemeOfSection S L s).range_subschemeι)

open KLOS.Lsim in
/-- `s₀ + t s₁` vanishes at every point of `𝔸¹_S` over a common zero of `s₀` and `s₁`. -/
theorem mem_zeroSetOf_graphSec {S : Scheme.{u}} (L : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (s₀ s₁ : Γ(L, ⊤))
    (x : 𝔸(PUnit.{u+1}; S)) (h0 : lineToBase S x ∈ zeroSetOf L s₀)
    (h1 : lineToBase S x ∈ zeroSetOf L s₁) :
    x ∈ zeroSetOf ((Scheme.Modules.pullback (lineToBase S)).obj L) (graphSec L s₀ s₁) := by
  have e0 : x ∈ zeroSetOf ((Scheme.Modules.pullback (lineToBase S)).obj L)
      (resSec (lineToBase S) L s₀) := by
    rw [zeroSetOf_resSec]; exact h0
  have e1 : x ∈ zeroSetOf ((Scheme.Modules.pullback (lineToBase S)).obj L)
      (resSec (lineToBase S) L s₁) := by
    rw [zeroSetOf_resSec]; exact h1
  intro hx
  unfold graphSec at hx
  rcases Stacks.Ample.nonvanishingLocus_add_subset _ _ _ hx with h | h
  · exact e0 h
  · exact e1 (Stacks.Ample.nonvanishingLocus_smul_subset _ _ _ h)

theorem isIrreducible_of_isInducing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : X → Y} (h : Topology.IsInducing φ) {s : Set X} (hs : IsIrreducible (φ '' s)) :
    IsIrreducible s := by
  refine ⟨hs.1.of_image, ?_⟩
  intro u v hu hv ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
  obtain ⟨u', hu', rfl⟩ := h.isOpen_iff.mp hu
  obtain ⟨v', hv', rfl⟩ := h.isOpen_iff.mp hv
  obtain ⟨_, ⟨c, hc, rfl⟩, hzu, hzv⟩ := hs.2 u' v' hu' hv' ⟨φ a, ⟨a, ha, rfl⟩, hau⟩
    ⟨φ b, ⟨b, hb, rfl⟩, hbv⟩
  exact ⟨c, hc, hzu, hzv⟩

theorem isIrreducible_inter_of_isOpen {X : Type*} [TopologicalSpace X] {Z U : Set X}
    (hZ : IsIrreducible Z) (hU : IsOpen U) (hn : (Z ∩ U).Nonempty) : IsIrreducible (Z ∩ U) := by
  refine ⟨hn, ?_⟩
  intro u v hu hv ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
  obtain ⟨z, hzZ, hzu, hzv⟩ := hZ.2 (u ∩ U) (v ∩ U) (hu.inter hU) (hv.inter hU)
    ⟨a, ha.1, hau, ha.2⟩ ⟨b, hb.1, hbv, hb.2⟩
  exact ⟨z, ⟨hzZ, hzu.2⟩, hzu.1, hzv.1⟩

end KLOS.Lsim.EtaIrr

end
