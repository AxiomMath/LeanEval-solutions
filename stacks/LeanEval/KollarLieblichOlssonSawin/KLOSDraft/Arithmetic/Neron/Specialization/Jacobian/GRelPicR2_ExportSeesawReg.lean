module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportUniq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L5

set_option maxSynthPendingDepth 3

/-!
# Rigidified line bundles trivial on all fibres, over a regular (possibly disconnected) base
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
  Stacks.SheafOfModules

open KLOS.Neron.Spec.R2 (RegularFibration IsGenericFieldPoint)

universe u

namespace KLOS.Neron.Spec.G.R2.Export

/-- Integral base case. -/
theorem pic_eq_zero_of_regularFibration {X S : Scheme.{u}} (p : X ⟶ S) (hp : RegularFibration p)
    (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) (N : X.picardGroup)
    (hrig : pullbackPicardHom s N = 0)
    (hfib : ∀ {K : Type u} [Field K] (y : Spec (CommRingCat.of K) ⟶ S),
      pullbackPicardHom (pullback.fst p y) N = 0) : N = 0 := by
  haveI := hp.isIntegral
  obtain ⟨W, hW, hNW⟩ := pic_trivial_on_dense_open hp
    (S.fromSpecResidueField (genericPoint S)) ⟨Iso.refl _, (Category.id_comp _).symm⟩ N
    (hfib _)
  obtain ⟨M, hM⟩ := pic_eq_pullback_of_trivial_on_open hp W hW N hNW
  exact picardGroup_eq_zero_of_pullback_of_section p s hs N M hM hrig

/-- A finite family of pairwise disjoint clopen connected opens covering a compact, locally
Noetherian scheme (its connected components). -/
theorem exists_connected_clopen_cover (S : Scheme.{u}) [IsLocallyNoetherian S] [CompactSpace S] :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → S.Opens), (Pairwise fun i j => Disjoint (V i) (V j)) ∧
      (⨆ i, V i = ⊤) ∧ (∀ i, IsClopen (V i : Set S)) ∧ (∀ i, ConnectedSpace (V i)) := by
  haveI : IsNoetherian S := (isNoetherian_iff S).2 ⟨inferInstance, inferInstance⟩
  haveI : NoetherianSpace S := inferInstance
  haveI : LocallyConnectedSpace S := inferInstance
  haveI : DiscreteTopology (_root_.ConnectedComponents S) := inferInstance
  haveI : Finite (_root_.ConnectedComponents S) := inferInstance
  have hclopen : ∀ c : _root_.ConnectedComponents S, IsClopen (_root_.ConnectedComponents.mk ⁻¹' {c} : Set S) :=
    fun c => ⟨(isClosed_discrete _).preimage _root_.ConnectedComponents.continuous_coe,
      (isOpen_discrete _).preimage _root_.ConnectedComponents.continuous_coe⟩
  refine ⟨_root_.ConnectedComponents S, inferInstance,
    fun c => ⟨_root_.ConnectedComponents.mk ⁻¹' {c}, (hclopen c).isOpen⟩, ?_, ?_, hclopen, ?_⟩
  · intro c d hcd
    rw [disjoint_iff, SetLike.ext'_iff]
    simp only [Opens.coe_inf, Opens.coe_bot]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro h1 h2
    exact hcd (h1.symm.trans h2)
  · rw [eq_top_iff]
    intro x _
    simp only [Opens.mem_iSup]
    exact ⟨_root_.ConnectedComponents.mk x, rfl⟩
  · intro c
    obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
    have hx : _root_.IsConnected (_root_.ConnectedComponents.mk ⁻¹' {_root_.ConnectedComponents.mk x} : Set S) := by
      rw [connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    exact _root_.isConnected_iff_connectedSpace.1 hx

open Scheme in
theorem pic_eq_zero_of_section_of_fibres_regular {X S : Scheme.{u}} (p : X ⟶ S)
    [SmoothOfRelativeDimension 1 p] [QuasiCompact p] [QuasiSeparated p]
    [GeometricallyConnected p] [IsLocallyNoetherian S] [CompactSpace S]
    {R : Type u} [CommRing R] [IsRegularRing R] (g : S ⟶ Spec (CommRingCat.of R)) [Smooth g]
    (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) (N : X.picardGroup)
    (hrig : pullbackPicardHom s N = 0)
    (hfib : ∀ {K : Type u} [Field K] (y : Spec (CommRingCat.of K) ⟶ S),
      pullbackPicardHom (pullback.fst p y) N = 0) : N = 0 := by
  obtain ⟨ι, hι, V, hdisj, hcover, hclopen, hconn⟩ := exists_connected_clopen_cover S
  refine pic_eq_zero_of_disjoint_cover (fun i => p ⁻¹ᵁ V i) ?_ ?_ N ?_
  · intro i j hij
    have h : Disjoint (V i) (V j) := hdisj hij
    show Disjoint (p ⁻¹ᵁ V i) (p ⁻¹ᵁ V j)
    rw [disjoint_iff] at h ⊢
    rw [← Scheme.Hom.preimage_inf, h]
    exact Scheme.Hom.preimage_bot p
  · rw [← Scheme.Hom.preimage_iSup, hcover]
    exact Scheme.Hom.preimage_top p
  · intro i
    haveI : ConnectedSpace (V i) := hconn i
    haveI : Smooth ((V i).ι ≫ g) := inferInstance
    have hregV : IsRegular (V i) := isRegular_of_smooth_over_regular ((V i).ι ≫ g)
    haveI : IsNormal (V i) := isNormal_of_isRegular _ hregV
    haveI : IsIntegral (V i) := Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal
    haveI : CompactSpace (V i) := isCompact_iff_compactSpace.1 (hclopen i).isClosed.isCompact
    have hsm : SmoothOfRelativeDimension 1 (p ∣_ V i) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
        (isPullback_morphismRestrict p (V i)).flip inferInstance
    haveI := hsm
    haveI : Smooth (p ∣_ V i) := SmoothOfRelativeDimension.smooth 1 _
    have hp' : RegularFibration (p ∣_ V i) :=
      ⟨inferInstance, inferInstance, inferInstance, hregV, hsm, inferInstance, inferInstance,
        fun x => isIntegral_fiber_of_smooth_of_geometricallyConnected (p ∣_ V i) x⟩
    have hP := (isPullback_morphismRestrict p (V i))
    let sV := hP.lift (𝟙 _) ((V i).ι ≫ s) (by simp [hs])
    have hsV1 : sV ≫ (p ∣_ V i) = 𝟙 _ := hP.lift_fst _ _ _
    have hsV2 : sV ≫ (p ⁻¹ᵁ V i).ι = (V i).ι ≫ s := hP.lift_snd _ _ _
    refine pic_eq_zero_of_regularFibration (p ∣_ V i) hp' sV hsV1 _ ?_ ?_
    · rw [← pullbackPicardHom_comp_apply, hsV2, pullbackPicardHom_comp_apply, hrig, map_zero]
    · intro K _ y
      have hP2 := (IsPullback.of_hasPullback (p ∣_ V i) y).paste_horiz hP.flip
      rw [← pullbackPicardHom_comp_apply]
      have : pullback.fst (p ∣_ V i) y ≫ (p ⁻¹ᵁ V i).ι =
          hP2.isoPullback.hom ≫ pullback.fst p (y ≫ (V i).ι) := hP2.isoPullback_hom_fst.symm
      rw [this, pullbackPicardHom_comp_apply, hfib (y ≫ (V i).ι), map_zero]

end KLOS.Neron.Spec.G.R2.Export

end
