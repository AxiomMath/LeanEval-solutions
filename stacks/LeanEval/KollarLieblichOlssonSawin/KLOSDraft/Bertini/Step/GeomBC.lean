module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.GeomAlgClosure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Descent

set_option maxSynthPendingDepth 3

/-!
# Base change of the reduced subscheme `Y = D_red` (helpers for `Step/Leaves.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Bertini.Step

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (K : Type u) [Field K] [Algebra k K]

theorem range_ιY (D : X.IdealSheafData) : Set.range (ιY D) = (D.support : Set X) := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal _

/-- The base change of a closed subscheme `ι : Z ⟶ X`, as a morphism `Z_K ⟶ X_K`. -/
def mapBC {Z : Scheme.{u}} (ι : Z ⟶ X) : baseChange (ι ≫ f) K ⟶ baseChange f K :=
  pullback.map (ι ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ι (𝟙 _) (𝟙 _) (by simp) (by simp)

theorem isPullback_mapBC {Z : Scheme.{u}} (ι : Z ⟶ X) :
    IsPullback (mapBC f K ι) (pullback.fst (ι ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ι := by
  refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback f
    (Spec.map (CommRingCat.ofHom (algebraMap k K)))).flip
  · simpa [mapBC] using (IsPullback.of_hasPullback (ι ≫ f)
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))).flip
  · simp [mapBC]

theorem range_mapBC {Z : Scheme.{u}} (ι : Z ⟶ X) :
    Set.range (mapBC f K ι) = baseChangeProj f K ⁻¹' Set.range ι := by
  have h := isPullback_mapBC f K ι
  have e : mapBC f K ι = h.isoPullback.hom ≫
      pullback.fst (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ι := by
    simp
  rw [e, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr h.isoPullback.hom.surjective, Set.image_univ]
  exact Scheme.Pullback.range_fst _ _

theorem baseChangeProj_mapBC {Z : Scheme.{u}} (ι : Z ⟶ X) (y : baseChange (ι ≫ f) K) :
    baseChangeProj f K (mapBC f K ι y) = ι (baseChangeProj (ι ≫ f) K y) := by
  have := (isPullback_mapBC f K ι).w
  exact (congrArg (fun g => (g : _ ⟶ X) y) this)

theorem image_mapBC {Z : Scheme.{u}} (ι : Z ⟶ X) (T : Set X) :
    mapBC f K ι '' (baseChangeProj (ι ≫ f) K ⁻¹' (ι ⁻¹' T)) =
      baseChangeProj f K ⁻¹' (Set.range ι ∩ T) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [baseChangeProj_mapBC]; exact ⟨_, rfl⟩
    · rw [baseChangeProj_mapBC]; exact hy
  · rintro ⟨hx1, hx2⟩
    have : x ∈ Set.range (mapBC f K ι) := by
      rw [range_mapBC]; exact hx1
    obtain ⟨y, rfl⟩ := this
    refine ⟨y, ?_, rfl⟩
    rw [baseChangeProj_mapBC] at hx2
    exact hx2

theorem isClosedImmersion_mapBC {Z : Scheme.{u}} (ι : Z ⟶ X) [IsClosedImmersion ι] :
    IsClosedImmersion (mapBC f K ι) :=
  MorphismProperty.of_isPullback (isPullback_mapBC f K ι).flip ‹_›

theorem irreducibleSpace_baseChange_of_irreducible {Z : Scheme.{u}} (ι : Z ⟶ X)
    [IsClosedImmersion ι]
    (h : IsIrreducible (baseChangeProj f K ⁻¹' Set.range ι)) :
    IrreducibleSpace (baseChange (ι ≫ f) K) := by
  haveI := isClosedImmersion_mapBC f K ι
  have hemb : Topology.IsEmbedding (mapBC f K ι) := (mapBC f K ι).isClosedEmbedding.isEmbedding
  rw [← range_mapBC] at h
  haveI : IrreducibleSpace (Set.range (mapBC f K ι)) := isIrreducible_iff_irreducibleSpace.mp h
  exact hemb.toHomeomorph.irreducibleSpace_iff.mpr this

theorem irreducibleSpace_baseChange_of_surjective {Z W : Scheme.{u}} {gZ : Z ⟶ Spec (.of k)}
    {gW : W ⟶ Spec (.of k)} (j : Z ⟶ W) [IsClosedImmersion j] [Surjective j] (hj : j ≫ gW = gZ)
    [IrreducibleSpace (baseChange gW K)] : IrreducibleSpace (baseChange gZ K) := by
  subst hj
  refine irreducibleSpace_baseChange_of_irreducible gW K j ?_
  rw [Set.range_eq_univ.mpr j.surjective, Set.preimage_univ]
  exact IrreducibleSpace.isIrreducible_univ _

theorem Dle_Dred (D : X.IdealSheafData) : D ≤ Dred D := by
  unfold Dred
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  exact Scheme.IdealSheafData.le_radical D

/-- The inclusion `Y ⟶ D` of the reduced subscheme into `D`. -/
def incY (D : X.IdealSheafData) : Yof D ⟶ D.subscheme := Scheme.IdealSheafData.inclusion (Dle_Dred D)

theorem incY_ι (D : X.IdealSheafData) : incY D ≫ D.subschemeι = ιY D := by
  simp [incY, ιY, Dred]

instance (D : X.IdealSheafData) : IsClosedImmersion (incY D) := by
  unfold incY; infer_instance

instance (D : X.IdealSheafData) : Surjective (incY D) := by
  constructor
  intro y
  have : D.subschemeι y ∈ Set.range (ιY D) := by
    rw [range_ιY, ← Scheme.IdealSheafData.range_subschemeι]; exact ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := this
  refine ⟨z, D.subschemeι.isClosedEmbedding.injective ?_⟩
  rw [← hz, ← incY_ι]; rfl

end KLOS.Bertini.Step

end
