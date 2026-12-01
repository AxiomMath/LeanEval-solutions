module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GCDense

set_option maxSynthPendingDepth 3

/-!
# Generic fibre of the graph closure: the connected model and its base changes

`ConnectedModel c` packages the comparison of a `K`-scheme `F` (the generic fibre of the graph
closure) with a geometrically connected `K`-scheme `Z` (the zero locus `Z(τᵢ − tᵢ τ₀)`): a proper
surjection `π : F ⟶ Z`, an isomorphism over the complement of a closed set `B` (the base locus) with
dense preimage of the complement, and a *geometric single-branch* condition at `B`.  From a model
we get connectedness of all base changes `F_L` by `connectedSpace_of_isClosedMap_surj_iso_off_finite`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji.GC

/-- A morphism that is an isomorphism over an open `W` is injective on, and open on, `f ⁻¹ W`. -/
theorem injOn_isOpen_image_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (W : Y.Opens)
    [IsIso (f ∣_ W)] :
    Set.InjOn f (f ⁻¹' (W : Set Y)) ∧
      ∀ U : Set X, IsOpen U → U ⊆ f ⁻¹' (W : Set Y) → IsOpen (f '' U) := by
  have key : ∀ a : ↥(f ⁻¹ᵁ W).toScheme, W.ι ((f ∣_ W) a) = f ((f ⁻¹ᵁ W).ι a) := fun a => by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  have hemb : Topology.IsOpenEmbedding (f ∣_ W) := (f ∣_ W).isOpenEmbedding
  have hι : Topology.IsOpenEmbedding W.ι := W.ι.isOpenEmbedding
  have hι' : Topology.IsOpenEmbedding (f ⁻¹ᵁ W).ι := (f ⁻¹ᵁ W).ι.isOpenEmbedding
  refine ⟨fun x1 hx1 x2 hx2 h => ?_, fun U hU hsub => ?_⟩
  · have h1 := key ⟨x1, hx1⟩
    have h2 := key ⟨x2, hx2⟩
    have : (f ∣_ W) ⟨x1, hx1⟩ = (f ∣_ W) ⟨x2, hx2⟩ :=
      hι.injective (h1.trans (h.trans h2.symm))
    exact congrArg Subtype.val (hemb.injective this)
  · have hU' : IsOpen ((f ⁻¹ᵁ W).ι ⁻¹' U) := hU.preimage (f ⁻¹ᵁ W).ι.continuous
    have : f '' U = W.ι '' ((f ∣_ W) '' ((f ⁻¹ᵁ W).ι ⁻¹' U)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, ⟨⟨x, hsub hx⟩, hx, rfl⟩, key ⟨x, hsub hx⟩⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨(f ⁻¹ᵁ W).ι a, ha, (key a).symm⟩
    rw [this]
    exact hι.isOpenMap _ (hemb.isOpenMap _ hU')

/-- The comparison of the generic fibre `c : F ⟶ Spec K` with a geometrically connected scheme. -/
structure ConnectedModel {K : Type u} [Field K] {F : Scheme.{u}} (c : F ⟶ Spec (.of K)) where
  Z : Scheme.{u}
  g : Z ⟶ Spec (.of K)
  π : F ⟶ Z
  comp : π ≫ g = c
  geomConn : GeometricallyConnected g
  lft : LocallyOfFiniteType g
  qc : QuasiCompact g
  proper : IsProper π
  surj : Surjective π
  B : Set Z
  isClosed_B : IsClosed B
  iso : IsIso (π ∣_ (⟨Bᶜ, isClosed_B.isOpen_compl⟩ : Z.Opens))
  dense : Dense ((fun x => π x) ⁻¹' Bᶜ)
  branch : ∀ (L : Type u) [Field L] (y : Spec (.of L) ⟶ Spec (.of K)) (z : ↥(pullback g y)),
    pullback.fst g y z ∈ B → ∀ w₁ w₂ : ↥(pullback g y), w₁ ⤳ z → w₂ ⤳ z →
      ∃ ξ, ξ ⤳ w₁ ∧ ξ ⤳ w₂

/-- **Density of the complement of the base locus is stable under field extension.**  `fst : Q ⟶ F`
is the base change of the flat morphism `Spec L ⟶ Spec K`; it is flat, hence generalizing, so a
generic point of `Q` maps to a generic point of `F`, which lies in every dense open `D`.  EXTERNAL
(flat ⟹ going down; [Stacks, 03HV]). -/
theorem dense_preimage_baseChange {K : Type u} [Field K] {L : Type u} [Field L]
    {F Q : Scheme.{u}} [IsLocallyNoetherian F] {c : F ⟶ Spec (.of K)} {y : Spec (.of L) ⟶ Spec (.of K)}
    {fst : Q ⟶ F} {snd : Q ⟶ Spec (.of L)} (h : IsPullback fst snd c y) {D : Set F}
    (hD : IsOpen D) (hdense : Dense D) : Dense ((fun x => fst x) ⁻¹' D) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = y := ⟨Spec.preimage y, Spec.map_preimage y⟩
  haveI : Flat (Spec.map φ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    show RingHom.Flat (φ.hom : K →+* L)
    letI := (φ.hom : K →+* L).toAlgebra
    exact Module.Flat.of_free
  haveI : Flat fst := MorphismProperty.of_isPullback (P := @Flat) h.flip inferInstance
  exact dense_preimage_of_flat fst hD hdense

/-- **Connectedness of all base changes of the generic fibre**, from a connected model. -/
theorem connectedSpace_of_model {K : Type u} [Field K] {F : Scheme.{u}}
    [IsLocallyNoetherian F] {c : F ⟶ Spec (.of K)} (M : ConnectedModel c) {L : Type u} [Field L]
    {y : Spec (.of L) ⟶ Spec (.of K)} {Q : Scheme.{u}} {fst : Q ⟶ F} {snd : Q ⟶ Spec (.of L)}
    (h : IsPullback fst snd c y) : ConnectedSpace Q := by
  haveI := M.lft
  haveI := M.qc
  haveI := M.proper
  haveI := M.surj
  haveI := M.geomConn
  let ZL := pullback M.g y
  let πL : Q ⟶ ZL := pullback.lift (fst ≫ M.π) snd (by rw [Category.assoc, M.comp]; exact h.w)
  have hsq : IsPullback fst πL M.π (pullback.fst M.g y) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd M.g y) (v₂₂ := M.g) (h₃₁ := y) ?_ ?_ ?_
    · rw [pullback.lift_snd, M.comp]; exact h
    · exact (pullback.lift_fst _ _ _).symm
    · exact IsPullback.of_hasPullback M.g y
  haveI : ConnectedSpace ZL :=
    M.geomConn.geometrically_connectedSpace y _ _ (IsPullback.of_hasPullback M.g y)
  haveI : IsNoetherian (pullback M.g y) :=
    { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }
  haveI : TopologicalSpace.NoetherianSpace ZL := IsNoetherian.noetherianSpace
  haveI : IsProper πL := MorphismProperty.of_isPullback (P := @IsProper) hsq M.proper
  haveI : Surjective πL := MorphismProperty.of_isPullback (P := @Surjective) hsq M.surj
  let W : ZL.Opens := pullback.fst M.g y ⁻¹ᵁ (⟨M.Bᶜ, M.isClosed_B.isOpen_compl⟩ : _root_.TopologicalSpace.Opens M.Z)
  haveI := M.iso
  haveI hiso : IsIso (πL ∣_ W) :=
    KLOS.Ji.BC.isIso_morphismRestrict_of_isPullback hsq.flip
      (⟨M.Bᶜ, M.isClosed_B.isOpen_compl⟩ : M.Z.Opens) W le_rfl
  have hW : (W : Set ZL) = (fun z => pullback.fst M.g y z) ⁻¹' M.Bᶜ := rfl
  obtain ⟨hinj, hopen⟩ := injOn_isOpen_image_of_isIso_restrict πL W
  have hDo : IsOpen ((fun x => M.π x) ⁻¹' M.Bᶜ) :=
    M.isClosed_B.isOpen_compl.preimage M.π.continuous
  have hd := dense_preimage_baseChange h hDo M.dense
  refine connectedSpace_of_isClosedMap_surj_iso_off_finite (fun x => πL x) πL.continuous
    (πL.isClosedMap) (fun z => by simpa using (inferInstance : Surjective πL).surj z)
    ((fun z => pullback.fst M.g y z) ⁻¹' M.B) ?_ ?_ ?_ ?_ ?_
  · have e2 : ∀ x, pullback.fst M.g y (πL x) = M.π (fst x) := fun x => by
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]
    have : (fun x => πL x) ⁻¹' ((fun z => pullback.fst M.g y z) ⁻¹' M.B)ᶜ =
        (fun x => fst x) ⁻¹' ((fun x => M.π x) ⁻¹' M.Bᶜ) := by
      ext x; simp [e2]
    rw [this]; exact hd
  · rw [← Set.preimage_compl, ← hW]; exact hinj
  · intro U hU hsub
    rw [← Set.preimage_compl, ← hW] at hsub
    exact hopen U hU hsub
  · exact (M.isClosed_B.preimage (pullback.fst M.g y).continuous).isOpen_compl
  · intro β hβ w₁ w₂ h1 h2
    exact M.branch L y β hβ w₁ w₂ h1 h2

/-- A connected model makes the generic fibre geometrically connected. -/
theorem geometricallyConnected_of_model {K : Type u} [Field K] {F : Scheme.{u}}
    [IsLocallyNoetherian F] {c : F ⟶ Spec (.of K)} (M : ConnectedModel c) : GeometricallyConnected c :=
  ⟨fun _ _ _ _ _ _ h => connectedSpace_of_model M h⟩

end KLOS.Ji.GC

end
