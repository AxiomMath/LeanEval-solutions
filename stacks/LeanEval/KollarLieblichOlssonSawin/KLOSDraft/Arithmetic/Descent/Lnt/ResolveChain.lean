module

public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.LipmanEquivalencePort
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Lipman.NormalSurfaceAssembly

set_option maxSynthPendingDepth 3

/-!
# Resolution by normalized blowups that is an isomorphism over the regular locus

The private bookkeeping of `StacksDraft/.../Resolution/LipmanEquivalencePort.lean`
(`hasResolutionByNormalizedBlowUps_of_local`, Stacks 0BGP) is copied (same statements and proofs,
credit: AxiomMath/stacks-project) so that the isomorphism of the resolution over the complement of
the singular locus, which that theorem forgets, can be kept.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

universe u

namespace KLOS.Descent.Lnt.Copy

/-- Properness of the structure morphism depends only on the isomorphism class over the base. -/
private theorem isProper_of_overIso {S : Scheme.{u}} {A B : Over S} (e : A ≅ B)
    (hB : IsProper B.hom) : IsProper A.hom := by
  let : IsIso e.hom.left := by
    simpa only [Over.forget_map] using Functor.map_isIso (Over.forget S) e.hom
  let : IsProper B.hom := hB
  rw [← e.hom.w]
  infer_instance


/-- Replacing the source of a normalized blowup step by an isomorphic object over the base: the
centre is carried along the isomorphism, and the normalized blowing up at the transported centre
is identified with the original one, the reduced closed subscheme of a point pulling back to the
reduced closed subscheme of its preimage along an isomorphism. -/
private theorem isNormalizedBlowUpOutside_of_source_iso {X : Scheme.{u}} (U : X.Opens)
    {A B C : Over X} (e : C ≅ A) (h : IsNormalizedBlowUpOutside U A B) :
    IsNormalizedBlowUpOutside U C B := by
  obtain ⟨hA, x, hx, hout, eB, heB⟩ := h
  let a : C.left ≅ A.left := (Over.forget X).mapIso e
  let y := a.inv x
  have hyx : a.hom y = x := by simp [y]
  have hCfin : ∀ V : C.left.Opens, IsCompact (V : Set C.left) →
      (irreducibleComponents V).Finite :=
    finite_irreducibleComponents_of_flat_preimmersion a.hom hA
  obtain ⟨hy, hideal⟩ := vanishingIdeal_singleton_comap_of_isIso a.hom x hx y hyx
  obtain ⟨g, hg⟩ :=
    exists_isPullback_normalizedBlowUp_comap a.hom hA hCfin x hx y hy hideal
  let : IsIso g := (MorphismProperty.IsStableUnderBaseChange.isomorphisms Scheme).of_isPullback
    hg.flip (show MorphismProperty.isomorphisms Scheme a.hom from inferInstance)
  refine ⟨hCfin, y, hy, ?_, eB ≪≫ (asIso g).symm, ?_⟩
  · have hw : C.hom y = A.hom x := by
      rw [← e.hom.w]
      show A.hom (a.hom y) = A.hom x
      rw [hyx]
    simpa only [hw] using hout
  · let νC := Stacks.Blowup.normalizedBlowUp C.left hCfin y hy
    let νA := Stacks.Blowup.normalizedBlowUp A.left hA x hx
    have hf : νC ≫ C.hom = g ≫ νA ≫ A.hom := by
      rw [← e.hom.w]
      show νC ≫ a.hom ≫ A.hom = g ≫ νA ≫ A.hom
      rw [← Category.assoc, ← hg.w, Category.assoc]
    have hi : inv g ≫ νC ≫ C.hom = νA ≫ A.hom := (IsIso.inv_comp_eq g).mpr hf
    show (eB.hom ≫ inv g) ≫ νC ≫ C.hom = B.hom
    rw [Category.assoc, hi, heB]


/-- A scheme is regular iff it is locally Noetherian with regular local rings. -/
private theorem isRegular_iff_isLocallyNoetherian_and_stalks (X : Scheme.{u}) :
    IsRegular X ↔ IsLocallyNoetherian X ∧ ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) := by
  simpa using (isRegular_tfae X).out 1 2 (by simp) (by simp)


/-- A closed point of the spectrum of a local ring is its closed point: a point is closed exactly
when its prime is maximal, and a local ring has only one maximal ideal. -/
private theorem eq_closedPoint_of_isClosed_singleton (R : Type u) [CommRing R] [IsLocalRing R]
    (x : Spec (.of R)) (hx : IsClosed ({x} : Set (Spec (.of R)))) :
    x = IsLocalRing.closedPoint R :=
  PrimeSpectrum.ext
    (IsLocalRing.eq_maximalIdeal ((PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx))

/-- **A resolution by normalized blowups of a normal base all of whose closed points lie outside
`U` is a sequence of proper normalized blowups at closed points outside `U`, with regular total
space.** Over a normal base the normalization step of the chain is an isomorphism, so the
sequence starts at the identity; the centre of each later step maps to a closed point of the base,
the stage it is taken on being proper over the base and hence a closed map. -/
private theorem exists_reflTransGen_of_hasResolutionByNormalizedBlowUps {S : Scheme.{u}}
    [IsNormal S] [IsLocallyNoetherian S] (U : S.Opens)
    (hU : ∀ z : S, IsClosed ({z} : Set S) → z ∉ (U : Set S))
    (hres : HasResolutionByNormalizedBlowUps S) :
    ∃ Z : Over S, Relation.ReflTransGen (IsProperNormalizedBlowUpOutside U)
        (Over.mk (𝟙 S)) Z ∧ IsProper Z.hom ∧ IsRegular Z.left := by
  obtain ⟨hS, X, f, hchain, hreg⟩ := hres
  have hseq : ∃ Z : Over S, Relation.ReflTransGen (IsProperNormalizedBlowUpOutside U)
      (Over.mk (𝟙 S)) Z ∧ Nonempty (Z ≅ Over.mk f) := by
    clear hreg
    induction hchain with
    | normalization hproper =>
      let : IsIso (Scheme.normalization S hS) :=
        (Scheme.isIso_normalization_iff_isNormal S hS).2 inferInstance
      exact ⟨Over.mk (𝟙 S), .refl,
        ⟨Over.isoMk (asIso (Scheme.normalization S hS)).symm (by simp)⟩⟩
    | @blowUp W g previous hW w hw hproper ih =>
      obtain ⟨Z, hZ, ⟨eZ⟩⟩ := ih
      let : IsProper g := previous.isProper
      have hwclosed : IsClosed ({g w} : Set S) := by
        simpa only [Set.image_singleton] using g.isClosedMap _ hw
      refine ⟨Over.mk (Stacks.Blowup.normalizedBlowUp W hW w hw ≫ g),
        hZ.tail ⟨isNormalizedBlowUpOutside_of_source_iso U eZ
          ⟨hW, w, hw, hU _ hwclosed, Iso.refl _, by simp⟩, hproper⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨Z, hZ, ⟨eZ⟩⟩ := hseq
  have hproperZ : IsProper Z.hom := isProper_of_overIso eZ hchain.isProper
  let : IsProper Z.hom := hproperZ
  let : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  exact ⟨Z, hZ, hproperZ, isRegular_of_iso ((Over.forget S).mapIso eZ) hreg⟩

/-! ### The singular points of a normal surface -/

/-- The finitely many singular points of a normal Noetherian scheme of dimension at most two,
packaged as the standing situation of [Stacks, Tag 0BFU]. -/
private def singularPointsSituation (N : Scheme.{u}) [IsNoetherian N] [IsNormal N]
    (hdim : topologicalKrullDim N ≤ 2) (hsing : (singularLocus N).Finite) :
    FinitePresentationAwayPointsSituation.{u} := by
  classical
  let T := {y : N // y ∈ singularLocus N}
  let : Fintype T := hsing.fintype
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  exact { S := N
          n := Fintype.card T
          points := fun i => (e i).1
          points_injective := fun i j h => e.injective (Subtype.ext h)
          points_closed := fun i =>
            isClosed_singleton_of_mem_singularLocus N hdim (e i).1 (e i).2
          complement_quasiCompact := inferInstance }

/-- The distinguished points of the situation attached to the singular locus are singular. -/
private theorem singularPointsSituation_points_mem (N : Scheme.{u}) [IsNoetherian N] [IsNormal N]
    (hdim : topologicalKrullDim N ≤ 2) (hsing : (singularLocus N).Finite)
    (i : Fin (singularPointsSituation N hdim hsing).n) :
    (singularPointsSituation N hdim hsing).points i ∈ singularLocus N := by
  classical
  let T := {y : N // y ∈ singularLocus N}
  let : Fintype T := hsing.fintype
  show ((Fintype.equivFin T).symm i).1 ∈ singularLocus N
  exact ((Fintype.equivFin T).symm i).2

/-- The distinguished points of the situation attached to the singular locus are exactly the
singular points. -/
private theorem singularPointsSituation_range (N : Scheme.{u}) [IsNoetherian N] [IsNormal N]
    (hdim : topologicalKrullDim N ≤ 2) (hsing : (singularLocus N).Finite) :
    Set.range (singularPointsSituation N hdim hsing).points = singularLocus N := by
  classical
  let T := {y : N // y ∈ singularLocus N}
  let : Fintype T := hsing.fintype
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  refine Set.Subset.antisymm ?_ ?_
  · rintro y ⟨i, rfl⟩
    exact singularPointsSituation_points_mem N hdim hsing i
  · intro y hy
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    exact ⟨i, congrArg Subtype.val hi⟩

/-- The complement of the singular locus is regular: its local rings are the local rings of the
scheme at points where those are regular. -/
private theorem isRegular_complement_singularPointsSituation (N : Scheme.{u}) [IsNoetherian N]
    [IsNormal N] (hdim : topologicalKrullDim N ≤ 2) (hsing : (singularLocus N).Finite) :
    IsRegular (singularPointsSituation N hdim hsing).complement.toScheme := by
  let D := singularPointsSituation N hdim hsing
  let : IsLocallyNoetherian D.S := inferInstanceAs (IsLocallyNoetherian N)
  let : IsLocallyNoetherian D.complement.toScheme :=
    isLocallyNoetherian_of_isOpenImmersion D.complement.ι
  refine (isRegular_iff_isLocallyNoetherian_and_stalks _).mpr ⟨inferInstance, fun x => ?_⟩
  have hx : D.complement.ι x ∉ singularLocus N := by
    rw [← singularPointsSituation_range N hdim hsing]
    exact x.2
  let : IsRegularLocalRing (D.S.presheaf.stalk (D.complement.ι x)) := not_not.mp hx
  exact IsRegularLocalRing.of_ringEquiv
    (asIso (D.complement.ι.stalkMap x)).commRingCatIsoToRingEquiv

/-! ### The resolution of singularities by normalized blowups -/

/-- If `f` is an isomorphism over an open `V`, its base change along any `h` with image in `V` is an
isomorphism (copied from `IntersectionTheoryDraft`, `DeformationFibres`). -/
theorem isIso_pullback_snd_of_range_subset {A B T : Scheme.{u}} (f : A ⟶ B) (V : B.Opens)
    [IsIso (f ∣_ V)] (h : T ⟶ B) (hh : Set.range h ⊆ V) : IsIso (pullback.snd f h) := by
  set h' := IsOpenImmersion.lift V.ι h (by rwa [Scheme.Opens.range_ι])
  have hfac : h' ≫ V.ι = h := IsOpenImmersion.lift_fac _ _ _
  have big : IsPullback (pullback.fst (f ∣_ V) h' ≫ (f ⁻¹ᵁ V).ι) (pullback.snd (f ∣_ V) h')
      f h := by
    rw [← hfac]
    exact ((IsPullback.of_hasPullback (f ∣_ V) h').flip.paste_vert
      (isPullback_morphismRestrict f V)).flip
  rw [(Iso.eq_inv_comp _).mpr big.isoPullback_hom_snd]
  infer_instance

/-- Variant of `hasResolutionByNormalizedBlowUps_of_local` keeping the isomorphism over the regular
locus of the normalization. -/
theorem exists_chain_of_local (Y : Scheme.{u}) [IsIntegral Y]
    [IsNoetherian Y]
    (hY : ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite)
    (hdim : topologicalKrullDim Y = 2)
    (hfin : IsFinite (Scheme.normalization Y hY))
    (hsing : (singularLocus (Y.normalizationScheme hY)).Finite)
    (hloc : ∀ y : Y.normalizationScheme hY, y ∈ singularLocus (Y.normalizationScheme hY) →
      HasResolutionByNormalizedBlowUps
        (Spec (.of ((Y.normalizationScheme hY).presheaf.stalk y)))) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Y.normalizationScheme hY),
      NormalizedBlowUpChain Y hY X (f ≫ Scheme.normalization Y hY) ∧ IsRegular X ∧
      ∀ W : (Y.normalizationScheme hY).Opens,
        (∀ n ∈ W, n ∉ singularLocus (Y.normalizationScheme hY)) → IsIso (f ∣_ W) := by
  classical
  let N := Y.normalizationScheme hY
  let ν := Scheme.normalization Y hY
  let : IsFinite ν := hfin
  let : IsNormal N := Scheme.isNormal_normalizationScheme Y hY
  let : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian ν
  let : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace ν
  let : IsNoetherian N := {}
  have hdimN : topologicalKrullDim N ≤ 2 :=
    (topologicalKrullDim_le_of_isIntegralHom ν).trans_eq hdim
  let D := singularPointsSituation N hdimN hsing
  let : IsLocallyNoetherian D.S := inferInstanceAs (IsLocallyNoetherian N)
  let : IsNormal D.S := inferInstanceAs (IsNormal N)
  have hcomponents : ∀ V : D.S.Opens, IsCompact (V : Set D.S) →
      (irreducibleComponents V).Finite := finite_irreducibleComponents_of_isCompact D.S
  have hlocal : ∀ i : Fin D.n, ∃ Z : Over (D.localScheme i),
      Relation.ReflTransGen (IsProperNormalizedBlowUpOutside (D.puncturedLocalScheme i))
        (Over.mk (𝟙 (D.localScheme i))) Z ∧ IsProper Z.hom ∧ IsRegular Z.left := by
    intro i
    let : Flat (D.S.fromSpecStalk (D.points i)) := flat_fromSpecStalk D.S (D.points i)
    let : IsNormal (D.localScheme i) :=
      isNormal_of_flat_preimmersion (D.S.fromSpecStalk (D.points i))
    let : IsLocallyNoetherian (D.localScheme i) := by
      show IsLocallyNoetherian (Spec (.of (D.S.presheaf.stalk (D.points i))))
      exact isLocallyNoetherian_Spec.mpr inferInstance
    refine exists_reflTransGen_of_hasResolutionByNormalizedBlowUps _ (fun z hz hzU => ?_) ?_
    · exact hzU (Set.mem_singleton_iff.mpr
        (eq_closedPoint_of_isClosed_singleton _ z hz))
    · exact hloc (D.points i) (singularPointsSituation_points_mem N hdimN hsing i)
  choose Z hZ hZproper hZreg using hlocal
  obtain ⟨A, hA, hAproper, hAlocal, ⟨eAU⟩⟩ :=
    D.exists_properNormalizedBlowUpSequence_of_local hcomponents Z hZ
  let : IsProper A.hom := hAproper
  let : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have hregU : IsRegular ((Over.pullback D.complement.ι).obj A).left := by
    let : IsLocallyNoetherian ((Over.pullback D.complement.ι).obj A).left :=
      isLocallyNoetherian_of_isOpenImmersion
        (Limits.pullback.fst A.hom D.complement.ι)
    exact isRegular_of_iso ((Over.forget _).mapIso eAU)
      (isRegular_complement_singularPointsSituation N hdimN hsing)
  have hregLocal : ∀ i, IsRegular
      ((Over.pullback (D.S.fromSpecStalk (D.points i))).obj A).left := by
    intro i
    let : IsProper ((Over.pullback (D.S.fromSpecStalk (D.points i))).obj A).hom := by
      show IsProper (Limits.pullback.snd A.hom (D.S.fromSpecStalk (D.points i)))
      infer_instance
    let : IsLocallyNoetherian ((Over.pullback (D.S.fromSpecStalk (D.points i))).obj A).left :=
      LocallyOfFiniteType.isLocallyNoetherian
        ((Over.pullback (D.S.fromSpecStalk (D.points i))).obj A).hom
    exact isRegular_of_iso ((Over.forget _).mapIso (hAlocal i).some) (hZreg i)
  have hregA : IsRegular A.left := D.isRegular_of_localizations A hregU hregLocal
  obtain ⟨X, f, hchain, ⟨eXA⟩⟩ :=
    exists_normalizedBlowUpChain_of_reflTransGen Y hY inferInstance D.complement hA
  let : IsProper (f ≫ ν) := hchain.isProper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (f ≫ ν)
  refine ⟨X, f, hchain, isRegular_of_iso ((Over.forget _).mapIso eXA) hregA, ?_⟩
  intro W hW
  have hsnd : IsIso (Limits.pullback.snd A.hom D.complement.ι) := by
    have : IsIso eAU.hom.left := inferInstanceAs (IsIso ((Over.forget _).map eAU.hom))
    have h := Over.w eAU.hom
    have h' : eAU.hom.left ≫ 𝟙 _ = Limits.pullback.snd A.hom D.complement.ι := h
    rw [← h']
    infer_instance
  have hrest : IsIso (A.hom ∣_ D.complement) := by
    have := (isPullback_morphismRestrict A.hom D.complement).flip.isoPullback_hom_snd
    have hh : IsIso ((isPullback_morphismRestrict A.hom D.complement).flip.isoPullback.hom ≫
        Limits.pullback.snd A.hom D.complement.ι) := inferInstance
    rwa [this] at hh
  let W' : D.S.Opens := W
  have hrange : Set.range W'.ι ⊆ (D.complement : Set D.S) := by
    rintro _ ⟨w, rfl⟩
    show W'.ι w ∉ Set.range D.points
    rw [singularPointsSituation_range N hdimN hsing]
    exact hW _ w.2
  haveI := isIso_pullback_snd_of_range_subset A.hom D.complement W'.ι hrange
  have hAW : IsIso (A.hom ∣_ W') := by
    have := (isPullback_morphismRestrict A.hom W').flip.isoPullback_hom_snd
    have hh : IsIso ((isPullback_morphismRestrict A.hom W').flip.isoPullback.hom ≫
        Limits.pullback.snd A.hom W'.ι) := inferInstance
    rwa [this] at hh
  let e := (Over.forget _).mapIso eXA
  haveI : IsIso e.hom := inferInstance
  have hf : f = e.hom ≫ A.hom := (Over.w eXA.hom).symm
  have key : IsIso (e.hom ∣_ (A.hom ⁻¹ᵁ W') ≫ A.hom ∣_ W') := inferInstance
  rw [← morphismRestrict_comp] at key
  rw [hf]
  exact key

/-- **Normal case** (copy of the wrapper `hasResolutionByNormalizedBlowUps_of_isNormal_of_singularLocus`),
keeping the isomorphism over every open consisting of regular points. -/
theorem exists_chain_of_isNormal_of_singularLocus (Y : Scheme.{u})
    [IsIntegral Y] [IsNoetherian Y] [IsNormal Y] (hdim : topologicalKrullDim Y = 2)
    (hsing : (singularLocus Y).Finite)
    (hloc : ∀ x ∈ singularLocus Y,
      HasResolutionByNormalizedBlowUps (Spec (.of (Y.presheaf.stalk x)))) :
    ∃ (hY : ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite)
      (X : Scheme.{u}) (g : X ⟶ Y), NormalizedBlowUpChain Y hY X g ∧ IsRegular X ∧
      ∀ V : Y.Opens, (∀ y ∈ V, y ∉ singularLocus Y) → IsIso (g ∣_ V) := by
  have hX := finite_irreducibleComponents_of_isCompact Y
  set ν := Scheme.normalization Y hX
  have : IsIso ν := (Scheme.isIso_normalization_iff_isNormal Y hX).2 inferInstance
  have hsingN : (singularLocus (Y.normalizationScheme hX)).Finite := by
    rw [show singularLocus (Y.normalizationScheme hX) = ν ⁻¹' singularLocus Y from
      Set.ext fun y => (mem_singularLocus_iff_of_isIso ν y).symm]
    exact hsing.preimage ν.isEmbedding.injective.injOn
  have hlocN : ∀ y : Y.normalizationScheme hX, y ∈ singularLocus (Y.normalizationScheme hX) →
      HasResolutionByNormalizedBlowUps
        (Spec (.of ((Y.normalizationScheme hX).presheaf.stalk y))) := by
    intro y hy
    have : IsNormal (Y.normalizationScheme hX) := Scheme.isNormal_normalizationScheme Y hX
    have : IsLocallyNoetherian (Y.normalizationScheme hX) :=
      LocallyOfFiniteType.isLocallyNoetherian ν
    have hnorm : ∀ (S : Scheme.{u}) [IsNormal S] (s : S),
        IsNormal (Spec (.of (S.presheaf.stalk s))) := fun S _ s => by
      have : Flat (S.fromSpecStalk s) := flat_fromSpecStalk S s
      exact isNormal_of_flat_preimmersion (S.fromSpecStalk s)
    have hn1 := hnorm Y (ν y)
    have := hnorm (Y.normalizationScheme hX) y
    have : IsLocallyNoetherian (Spec (.of ((Y.normalizationScheme hX).presheaf.stalk y))) :=
      isLocallyNoetherian_Spec.mpr inferInstance
    exact @HasResolutionByNormalizedBlowUps.of_iso _ _ hn1 _ _
      (Scheme.Spec.mapIso (asIso (ν.stalkMap y)).op).symm
      (hloc (ν y) ((mem_singularLocus_iff_of_isIso ν y).mpr hy))
  obtain ⟨X, f, hchain, hreg, hiso⟩ := exists_chain_of_local Y hX hdim inferInstance hsingN hlocN
  refine ⟨hX, X, f ≫ ν, hchain, hreg, fun V hV => ?_⟩
  have h1 : IsIso (f ∣_ (ν ⁻¹ᵁ V)) := by
    refine hiso _ fun n hn hsn => hV (ν n) hn ?_
    exact (mem_singularLocus_iff_of_isIso ν n).mpr hsn
  have h2 : IsIso (ν ∣_ V) := inferInstance
  have h3 : IsIso (f ∣_ (ν ⁻¹ᵁ V) ≫ ν ∣_ V) := by
    haveI := h1
    haveI := h2
    infer_instance
  rwa [← morphismRestrict_comp] at h3

theorem isRegularLocalRing_of_isRegular_opens {X : Scheme.{u}} (V : X.Opens)
    (hV : AlgebraicGeometry.IsRegular V.toScheme) (y : X) (hy : y ∈ V) :
    IsRegularLocalRing (X.presheaf.stalk y) := by
  let x : V.toScheme := ⟨y, hy⟩
  have h1 : IsRegularLocalRing (V.toScheme.presheaf.stalk x) :=
    AlgebraicGeometry.IsRegular.isRegularLocalRing_stalk hV x
  have hI : IsIso (V.ι.stalkMap x) := inferInstance
  exact IsRegularLocalRing.of_ringEquiv (asIso (V.ι.stalkMap x)).symm.commRingCatIsoToRingEquiv

end KLOS.Descent.Lnt.Copy

end
