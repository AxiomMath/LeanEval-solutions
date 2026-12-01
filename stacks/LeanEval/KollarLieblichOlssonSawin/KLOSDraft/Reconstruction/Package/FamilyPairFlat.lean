module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyPair
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyIso

set_option maxSynthPendingDepth 3

/-!
# Flatness of `B = Z(s_f) ∩ Z(s_g)` over the base
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Family

variable {X : Scheme.{u}} {κ : Type u} [Field κ] {g : X ⟶ Spec (.of κ)} {M : X.Modules}
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] {n : ℕ} {b : Fin n → Γ(M, ⊤)}
  {T : Scheme.{u}} {h : T ⟶ Spec (.of κ)}

/-- `B` is cut out in `D` by `Z(s_g)`. -/
theorem flat_famπB_of_isRelativeEffectiveCartierDivisor (af ag : Fin n → Γ(T, ⊤))
    (H : Stacks.Divisors.IsRelativeEffectiveCartierDivisor (famπD g M b h af)
      ((fam g M b h ag).comap (fam g M b h af).subschemeι)) :
    Flat (famπB g M b h af ag) := by
  set ιf := (fam g M b h af).subschemeι
  let hiso := ((fam g M b h ag).comapIso ιf)
  have e : famπB g M b h af ag =
      hiso.inv ≫ (((fam g M b h ag).comap ιf).subschemeι ≫ famπD g M b h af) := by
    have e1 : hiso.inv ≫ ((fam g M b h ag).comap ιf).subschemeι =
        pullback.fst ιf (fam g M b h ag).subschemeι := by
      rw [Iso.inv_comp_eq]
      exact (Scheme.IdealSheafData.comapIso_hom_fst _ _).symm
    rw [← Category.assoc, e1]
  rw [e]
  haveI := H.2
  haveI : Flat hiso.inv := inferInstance
  infer_instance

theorem aux_dim2 (d dX : WithBot ℕ∞) (hbot : d ≠ ⊥) (hfin : dX < ⊤) (h1 : d + 2 ≤ dX)
    (h2 : dX ≤ d + 1) : False := by
  induction d using WithBot.recBotCoe with
  | bot => exact hbot rfl
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) + 2 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [show (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) from rfl, ← WithBot.coe_add]
        simp
      rw [this] at h1
      exact absurd (lt_of_le_of_lt h1 hfin) (lt_irrefl _)
    | coe n =>
      have h3 := h1.trans h2
      have h1' : (((n : ℕ∞) + 2 : ℕ∞) : WithBot ℕ∞) ≤ (((n : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) := by
        simpa using h3
      have h2' := WithBot.coe_le_coe.1 h1'
      have h3' : ((n + 2 : ℕ) : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by simpa using h2'
      have := ENat.coe_le_coe.1 h3'
      omega

/-- Every component of `D_t` has dimension `≥ dim X - 1`. -/
theorem dim_le_component_add_one_fiber [IsIntegral X] [LocallyOfFiniteType g]
    (hr : GeometricallyReduced g) (hi : GeometricallyIrreducible g) (hb : IndepSections g M b)
    (af : Fin n → Γ(T, ⊤))
    (hf : ∀ t : T, ∃ i, (T.fromSpecResidueField t).appTop (af i) ≠ 0) (t : T)
    (Z : Set ((famπD g M b h af).fiber t))
    (hZ : Z ∈ irreducibleComponents ((famπD g M b h af).fiber t)) :
    topologicalKrullDim X ≤ topologicalKrullDim Z + 1 := by
  set q := pullback.snd g h with hq
  set Zf := fam g M b h af with hZf
  set fq := q.fiberι t with hfq
  haveI : IsIntegral (q.fiber t) := isIntegral_of_isPullback hr hi _ _ _ (isPullback_fiber h t)
  haveI : LocallyOfFiniteType q := inferInstance
  haveI hLFT : LocallyOfFiniteType (q.fiberToSpecResidueField t) :=
    show LocallyOfFiniteType (pullback.snd q (T.fromSpecResidueField t)) from inferInstance
  have hdimY : topologicalKrullDim (q.fiber t) = topologicalKrullDim X :=
    topologicalKrullDim_eq_of_isPullback hr hi _ _ _ (isPullback_fiber h t)
  have hs := pullbackGlobalSections_fiber_ne_zero hb h af hf t
  have e := zeroScheme_pullback' fq ((Scheme.Modules.pullback (pullback.fst g h)).obj M)
    (secOf M (pullback.fst g h) b (fun i => q.appTop (af i)))
  obtain ⟨u, hu⟩ := exists_isPullback_of_comap fq Zf _ e.symm
  have hpb : IsPullback u ((zeroScheme (q.fiber t) _ _).subschemeι ≫ q.fiberToSpecResidueField t)
      (famπD g M b h af) (T.fromSpecResidueField t) :=
    (hu.paste_horiz (IsPullback.of_hasPullback q (T.fromSpecResidueField t)).flip).flip
  let φ := hpb.isoPullback
  obtain ⟨hZ', hdimZ⟩ := exists_mem_irreducibleComponents_image φ.hom.homeomorph Z hZ
  have := @topologicalKrullDim_le_component_add_one (T.residueField t) _ (q.fiber t) _
    (q.fiberToSpecResidueField t) hLFT _ _ _ hs _ hZ'
  rwa [hdimY, hdimZ] at this

/-- The dimension argument: generic points of components of `D_t` are not in `B_t`. -/
theorem generic_notMem_support [IsIntegral X] [LocallyOfFiniteType g]
    [QuasiCompact g] (hr : GeometricallyReduced g) (hi : GeometricallyIrreducible g)
    (hb : IndepSections g M b) (af ag : Fin n → Γ(T, ⊤))
    (hf : ∀ t : T, ∃ i, (T.fromSpecResidueField t).appTop (af i) ≠ 0)
    (hdim : ∀ t : T, Scheme.Hom.fiberDimension (famπB g M b h af ag) t + 2 ≤ topologicalKrullDim X)
    (t : T) :
    ∀ Z ∈ irreducibleComponents ((famπD g M b h af).fiber t), ∀ ξ : (famπD g M b h af).fiber t,
      IsGenericPoint ξ Z →
      ξ ∉ (((fam g M b h ag).comap (fam g M b h af).subschemeι).comap
        ((famπD g M b h af).fiberι t)).support := by
  intro Z hZ ξ hξ hmem
  set ιf := (fam g M b h af).subschemeι
  set I := (fam g M b h ag).comap ιf with hI
  set Ft := (famπD g M b h af).fiberι t
  have hZsub : Z ⊆ (I.comap Ft).supportSet := by
    rw [← hξ.def]
    exact closure_minimal (Set.singleton_subset_iff.2 hmem) (I.comap Ft).isClosed_supportSet
  have h1 : topologicalKrullDim Z ≤ topologicalKrullDim ((I.comap Ft).subscheme) := by
    rw [Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion (I.comap Ft).subschemeι,
      Scheme.IdealSheafData.range_subschemeι]
    exact topologicalKrullDim_le_of_subset hZsub
  -- `(I.comap Ft).subscheme` is the fibre of `B`
  obtain ⟨uA, hA⟩ := exists_isPullback_of_comap Ft I (I.comap Ft) rfl
  have hB : IsPullback uA ((I.comap Ft).subschemeι ≫ (famπD g M b h af).fiberToSpecResidueField t)
      (I.subschemeι ≫ famπD g M b h af) (T.fromSpecResidueField t) :=
    (hA.paste_horiz (IsPullback.of_hasPullback (famπD g M b h af)
      (T.fromSpecResidueField t)).flip).flip
  have h2 := topologicalKrullDim_eq_fiberDimension _ _ t _ hB
  let hiso := ((fam g M b h ag).comapIso ιf)
  have e : I.subschemeι ≫ famπD g M b h af = hiso.hom ≫ famπB g M b h af ag := by
    have e1 : hiso.hom ≫ pullback.fst ιf (fam g M b h ag).subschemeι = I.subschemeι :=
      Scheme.IdealSheafData.comapIso_hom_fst _ _
    rw [← e1, Category.assoc]
  rw [e, fiberDimension_iso_comp] at h2
  have h3 := dim_le_component_add_one_fiber hr hi hb af hf t Z hZ
  have h4 := hdim t
  rw [← h2] at h4
  have hfin := topologicalKrullDim_lt_top g
  have hZne : (0 : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
    obtain ⟨z⟩ : Nonempty Z := hZ.1.nonempty.to_subtype
    unfold topologicalKrullDim
    exact Order.krullDim_nonneg_iff.mpr
      ⟨⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  set d := topologicalKrullDim ((I.comap Ft).subscheme)
  have hd1 : d + 2 ≤ topologicalKrullDim X := h4
  have hbot : d ≠ ⊥ := fun hb => by
    have := hZne.trans h1
    rw [hb] at this
    exact absurd this (by simp)
  exact aux_dim2 d _ hbot hfin hd1 (h3.trans (add_le_add_left h1 1))

theorem flat_famπB [IsIntegral X] [LocallyOfFiniteType g] [QuasiCompact g] [IsLocallyNoetherian T]
    (hr : GeometricallyReduced g) (hi : GeometricallyIrreducible g) (hb : IndepSections g M b)
    (af ag : Fin n → Γ(T, ⊤))
    (hf : ∀ t : T, ∃ i, (T.fromSpecResidueField t).appTop (af i) ≠ 0)
    (hred : ∀ t : T, GeometricallyReduced ((famπD g M b h af).fiberToSpecResidueField t))
    (hdim : ∀ t : T, Scheme.Hom.fiberDimension (famπB g M b h af ag) t + 2 ≤ topologicalKrullDim X) :
    Flat (famπB g M b h af ag) := by
  have hflat : Flat (famπD g M b h af) := flat_zeroScheme_univ hr hi hb h af hf
  haveI : LocallyOfFinitePresentation (famπD g M b h af) := inferInstance
  refine flat_famπB_of_isRelativeEffectiveCartierDivisor af ag ?_
  refine Stacks.Divisors.isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres
    (famπD g M b h af) _ ?_ fun t => ?_
  · have e := zeroScheme_pullback' (fam g M b h af).subschemeι
      ((Scheme.Modules.pullback (pullback.fst g h)).obj M)
      (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (ag i)))
    have hlp := Stacks.AbelMap.isLocallyPrincipal_zeroScheme
      ((Scheme.Modules.pullback (fam g M b h af).subschemeι).obj
        ((Scheme.Modules.pullback (pullback.fst g h)).obj M))
      (pullbackGlobalSections (fam g M b h af).subschemeι _
        (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (ag i))))
    rw [e] at hlp
    exact hlp
  · set ιf := (fam g M b h af).subschemeι
    set Ft := (famπD g M b h af).fiberι t
    have e1 := zeroScheme_pullback' ιf
      ((Scheme.Modules.pullback (pullback.fst g h)).obj M)
      (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (ag i)))
    have e2 := zeroScheme_pullback' Ft
      ((Scheme.Modules.pullback ιf).obj ((Scheme.Modules.pullback (pullback.fst g h)).obj M))
      (pullbackGlobalSections ιf _
        (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (ag i))))
    have hred' : IsReduced ((famπD g M b h af).fiber t) :=
      (hred t).1 (𝟙 _) (𝟙 _) _ (IsPullback.id_horiz _)
    haveI : LocallyOfFiniteType ((famπD g M b h af).fiberToSpecResidueField t) := inferInstance
    haveI : IsLocallyNoetherian ((famπD g M b h af).fiber t) :=
      LocallyOfFiniteType.isLocallyNoetherian ((famπD g M b h af).fiberToSpecResidueField t)
    have := isEffectiveCartierDivisor_zeroScheme_of_isReduced
      ((Scheme.Modules.pullback Ft).obj ((Scheme.Modules.pullback ιf).obj
        ((Scheme.Modules.pullback (pullback.fst g h)).obj M)))
      (pullbackGlobalSections Ft _ (pullbackGlobalSections ιf _
        (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (ag i)))))
      (by
        rw [e2, e1]
        exact generic_notMem_support hr hi hb af ag hf hdim t)
    rw [e2, e1] at this
    exact this

end KLOS.Family

end
