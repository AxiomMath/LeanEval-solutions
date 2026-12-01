module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExt.BC

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
end Ext

end KLOS.Ji

end
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Neron

universe u

namespace KLOS.Ji

namespace Ext

/-! ### Base-change facts (proved leaves)

All statements below are the standard compatibilities of the objects of Ji's argument with a
field extension `K ⊇ k` of characteristic `0`; in the objects `X_K`, `X'_K`, `T_K`, `U_K`, `Z_K` the
structure morphism over `Spec K` is the base change (`Bertini.baseChange`, `Lefschetz.bcStruct`). -/

section BCFacts

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
variable {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- The pull-back `s ↦ s_K` of a global section of `L` to `X_K`. -/
def bcΓ (f : X ⟶ Spec (.of k)) (L : X.Modules) (s : Γ(L, ⊤)) :
    Γ(Lefschetz.bcModule f K L, ⊤) :=
  AlgebraicGeometry.pullbackGlobalSections (Lefschetz.bcProj f K) L s

/-- **`X_K` is a normal projective variety over `K`** (char `0`: `X` geometrically integral and
geometrically normal, since `k` is algebraically closed in `K(X)` and `K/k` is separable).  The
analogue of `Lefschetz.npvar_baseChange` for an arbitrary extension (no `IsAlgClosure`). -/
theorem npvar_bc (hX : NPVar X k f) : NPVar (Bertini.baseChange f K) K (Lefschetz.bcStruct f K) :=
  KLOS.Ji.BC.npvar_baseChange_of_npvar hX

/-- Dimension is invariant under base change along a field extension. -/
theorem topologicalKrullDim_bc (hX : NPVar X k f) :
    topologicalKrullDim (Bertini.baseChange f K) = topologicalKrullDim X := by
  haveI : LocallyOfFiniteType f := (hX.isProper).toLocallyOfFiniteType
  exact KLOS.Ji.BC.topologicalKrullDim_baseChange_eq f

/-- Ampleness is stable under base change (arbitrary extension). -/
theorem isAmple_bc (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) :
    Scheme.Modules.IsAmple (Bertini.baseChange f K) (Lefschetz.bcModule f K L) :=
  KLOS.Ji.BC.isAmple_pullback_fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) L hL

variable {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {m : ℕ} {σ : Fin (m + 1) → Γ(L, ⊤)}
  {X' : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}

/-- The base locus of the base-changed sections is the preimage of the base locus. -/
theorem baseLocus_bc :
    baseLocus (L := Lefschetz.bcModule f K L) (fun i => bcΓ K f L (σ i)) =
      Lefschetz.bcProj f K ⁻¹' baseLocus σ := by
  ext x
  simp only [baseLocus, Set.mem_setOf_eq, Set.mem_preimage]
  refine forall_congr' fun i => ?_
  have := congrArg (fun I => x ∈ I.support) (Stacks.Divisors.zeroScheme_pullback
    (Lefschetz.bcProj f K) L (σ i))
  simp only [Scheme.IdealSheafData.support_comap] at this
  exact (Iff.of_eq this)

/-- The base-free open set is nonempty when the base locus is finite and `dim X ≥ 3`
(a finite closed subset has codimension `≥ 2`, so it misses the generic point). -/
theorem baseFreeOpen_nonempty_of_finite (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X]
    (hdim : 3 ≤ topologicalKrullDim X) (hfin : (baseLocus σ).Finite) :
    (baseFreeOpen σ : Set X).Nonempty := by
  have hc := isCodimTwo_of_finite hX hdim (isClosed_baseLocus σ) hfin
  refine ⟨genericPoint X, fun h => ?_⟩
  have h0 : coheight (genericPoint X) = 0 := by
    refine coheight_eq_zero.mpr fun y hy => ?_
    exact Scheme.le_iff_specializes.mpr (genericPoint_specializes y)
  have := hc.2 _ h
  rw [h0] at this
  simp at this

/-- **`X'_K` is integral** (proved leaf).  `X'` is integral and birational to `X` (`p` is an
isomorphism over the dense open `X ∖ B`), `k` is algebraically closed in `K(X') = K(X)` and `K/k`
is separable (char `0`), so `X'_K` is geometrically integral.  (Reduction: `X'_K` is normal
hence reduced; every generic point of `X'_K` lies over the generic point of `X'` by flatness of
`X'_K → X'`, hence in `p_K⁻¹(X_K ∖ B_K) ≅ X_K ∖ B_K`, which is irreducible by `npvar_bc`.) -/
theorem isIntegral_graphClosure_bc (hX : NPVar X k f) (hG : IsGraphClosure σ f X' p q)
    (hU : (baseFreeOpen σ : Set X).Nonempty) :
    IsIntegral (Bertini.baseChange (p ≫ f) K) := by
  haveI : CharZero k := hX.charZero
  haveI : IsNormal X' := isNormal_of_isNormalScheme hG.isNormal
  haveI := hG.isIntegral
  haveI : IsNormal (Bertini.baseChange (p ≫ f) K) :=
    KLOS.Bertini.Conn.isNormal_pullback (p ≫ f) K
  have hpK := isPullback_bcMapEq (k := k) K p (g := f) (h' := p ≫ f) rfl
  let U := baseFreeOpen σ
  let UK := baseFreeOpen (L := Lefschetz.bcModule f K L) (fun i => bcΓ K f L (σ i))
  have hUK : Lefschetz.bcProj f K ⁻¹ᵁ U = UK := by
    ext x
    show Lefschetz.bcProj f K x ∈ (baseLocus σ)ᶜ ↔ x ∈ (baseLocus (L := Lefschetz.bcModule f K L)
      (fun i => bcΓ K f L (σ i)))ᶜ
    rw [baseLocus_bc]; rfl
  haveI := hG.isIso_over
  haveI hiso : IsIso (Lefschetz.bcMap (f := f) K p ∣_ UK) :=
    KLOS.Ji.BC.isIso_morphismRestrict_of_isPullback hpK U UK hUK.ge
  have hsurjX : Function.Surjective (Lefschetz.bcProj f K) :=
    KLOS.Ji.BC.surjective_fst_of_isPullback
      (IsPullback.of_hasPullback f (specK (k := k) K))
      (KLOS.Ji.BC.surjective_specMap_field (algebraMap k K) |>.surj)
  have hUKne : (UK : Set (Bertini.baseChange f K)).Nonempty := by
    obtain ⟨u, hu⟩ := hU
    obtain ⟨x, hx⟩ := hsurjX u
    exact ⟨x, by rw [← hUK]; show Lefschetz.bcProj f K x ∈ U; rw [hx]; exact hu⟩
  haveI := (npvar_bc K hX).irreducible
  have hUKirr : IsIrreducible (UK : Set (Bertini.baseChange f K)) :=
    ⟨hUKne, (PreirreducibleSpace.isPreirreducible_univ).open_subset UK.isOpen (Set.subset_univ _)⟩
  let P := Lefschetz.bcMap (f := f) K p
  let g : Bertini.baseChange (p ≫ f) K ⟶ X' := Lefschetz.bcProj (p ≫ f) K
  haveI : Flat (specK (k := k) K) := inferInstance
  haveI : Flat g :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback (p ≫ f) (specK (k := k) K)).flip
      ‹Flat (specK (k := k) K)›
  let W : X'.Opens := p ⁻¹ᵁ U
  have hWne : (W : Set X').Nonempty := by
    obtain ⟨u, hu⟩ := hU
    obtain ⟨x, hx⟩ := (inferInstance : Surjective (p ∣_ U)).surj ⟨u, hu⟩
    exact ⟨x.1, x.2⟩
  have hVeq : (g ⁻¹ᵁ W : (Bertini.baseChange (p ≫ f) K).Opens) = P ⁻¹ᵁ UK := by
    ext y
    have hw := congrArg (fun φ => φ y) (hpK.w)
    simp only [Scheme.Hom.comp_apply] at hw
    show p (g y) ∈ U ↔ P y ∈ UK
    rw [← hUK]
    show p (g y) ∈ U ↔ Lefschetz.bcProj f K (P y) ∈ U
    rw [show Lefschetz.bcProj f K (P y) = p (g y) from hw]
  have hVirr : IsIrreducible ((g ⁻¹ᵁ W : (Bertini.baseChange (p ≫ f) K).Opens) :
      Set (Bertini.baseChange (p ≫ f) K)) := by
    rw [hVeq]
    let e := Scheme.homeoOfIso (asIso (P ∣_ UK))
    haveI : IrreducibleSpace UK := Subtype.irreducibleSpace hUKirr
    haveI : IrreducibleSpace ↥(P ⁻¹ᵁ UK) := e.symm.surjective.irreducibleSpace e.symm.continuous
    have := (IrreducibleSpace.isIrreducible_univ ↥(P ⁻¹ᵁ UK)).image _
      (continuous_subtype_val.continuousOn)
    convert this using 1
    ext y; simp
  haveI := KLOS.Ji.BC.irreducibleSpace_of_flat_of_irreducible_preimage g W hWne hVirr
  exact KLOS.Ji.BC.isIntegral_of_isNormalScheme_of_irreducibleSpace
    (KLOS.isNormalScheme_of_isNormal _)

/-- **Compatibility of the graph maps with base change** (proved leaf).  Over `X_K ∖ B_K` the
map `q_K ∘ p_K⁻¹` is the morphism `graphMap` defined by the sections `σ_K`.  (Proof sketch:
both sides agree after `ℙᵐ_K → ℙᵐ_k` by `qBC_fst`, `hG.compat` and
`Stacks.ProjectiveFromSections.comp_toProjectiveSpaceOver`, and after `ℙᵐ_K → Spec K`; use the
cartesian square `isPullback_projectiveSpaceOverMap`.) -/
theorem graphClosure_bc_compat (hX : NPVar X k f) (hG : IsGraphClosure σ f X' p q)
    [IsIso (Lefschetz.bcMap (f := f) K p ∣_ baseFreeOpen (L := Lefschetz.bcModule f K L)
      (fun i => bcΓ K f L (σ i)))] :
    inv (Lefschetz.bcMap (f := f) K p ∣_ baseFreeOpen (L := Lefschetz.bcModule f K L)
        (fun i => bcΓ K f L (σ i))) ≫
      (Lefschetz.bcMap (f := f) K p ⁻¹ᵁ baseFreeOpen (L := Lefschetz.bcModule f K L)
        (fun i => bcΓ K f L (σ i))).ι ≫ qBC K q hG.over_k =
      graphMap (L := Lefschetz.bcModule f K L) (fun i => bcΓ K f L (σ i)) (Lefschetz.bcStruct f K) := by
  have hpK := isPullback_bcMapEq (k := k) K p (g := f) (h' := p ≫ f) rfl
  let U := baseFreeOpen σ
  let UK := baseFreeOpen (L := Lefschetz.bcModule f K L) (fun i => bcΓ K f L (σ i))
  let P := Lefschetz.bcMap (f := f) K p
  let g : Bertini.baseChange (p ≫ f) K ⟶ X' := Lefschetz.bcProj (p ≫ f) K
  let π : Bertini.baseChange f K ⟶ X := Lefschetz.bcProj f K
  have hUK : π ⁻¹ᵁ U = UK := by
    ext x
    show π x ∈ (baseLocus σ)ᶜ ↔ x ∈ (baseLocus (L := Lefschetz.bcModule f K L)
      (fun i => bcΓ K f L (σ i)))ᶜ
    rw [baseLocus_bc]; rfl
  have hsq : P ≫ π = g ≫ p := hpK.w
  have hr : Set.range (UK.ι ≫ π) ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show π (UK.ι x) ∈ U
    have : UK.ι x ∈ π ⁻¹ᵁ U := by rw [hUK]; exact x.2
    exact this
  let r : (UK : Scheme) ⟶ (U : Scheme) := IsOpenImmersion.lift U.ι (UK.ι ≫ π) hr
  have hr_ι : r ≫ U.ι = UK.ι ≫ π := IsOpenImmersion.lift_fac _ _ _
  let W := p ⁻¹ᵁ U
  let V := P ⁻¹ᵁ UK
  have hg : Set.range (V.ι ≫ g) ⊆ Set.range W.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    show p (g y.1) ∈ U
    have h1 : P y.1 ∈ UK := y.2
    rw [← hUK] at h1
    have h2 : π (P y.1) ∈ U := h1
    have := congrArg (fun φ => φ y.1) hsq
    simp only [Scheme.Hom.comp_apply] at this
    rwa [this] at h2
  let gW : (V : Scheme) ⟶ (W : Scheme) := IsOpenImmersion.lift W.ι (V.ι ≫ g) hg
  have hgW : gW ≫ W.ι = V.ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  haveI := hG.isIso_over
  have claim : gW ≫ (p ∣_ U) = (P ∣_ UK) ≫ r := by
    refine (cancel_mono U.ι).1 ?_
    have e1 : (gW ≫ p ∣_ U) ≫ U.ι = V.ι ≫ g ≫ p := by
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hgW, Category.assoc]
    have e2 : ((P ∣_ UK) ≫ r) ≫ U.ι = V.ι ≫ P ≫ π := by
      rw [Category.assoc, hr_ι, ← Category.assoc, morphismRestrict_ι, Category.assoc]
    rw [e1, e2, hsq]
  have hinv : inv (P ∣_ UK) ≫ gW = r ≫ inv (p ∣_ U) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact claim
  have hsq' : r ≫ (U.ι ≫ f) = (UK.ι ≫ Lefschetz.bcStruct f K) ≫ specK (k := k) K := by
    rw [← Category.assoc, hr_ι, Category.assoc, Category.assoc]
    congr 1
    exact pullback.condition
  have hiso := KLOS.Ji.BC.isomorphic_pullbackTuple_square L σ π U.ι UK.ι r hr_ι
    (Stacks.InvertiblePullback.isInvertibleModule_pullback U.ι L)
    (Stacks.InvertiblePullback.isInvertibleModule_pullback UK.ι (Lefschetz.bcModule f K L))
    (generatesStalks_baseFreeOpen σ)
    (generatesStalks_baseFreeOpen (L := Lefschetz.bcModule f K L) (fun i => bcΓ K f L (σ i)))
  have h1 := KLOS.Ji.BC.toProjectiveSpaceOver_comp_projectiveSpaceOverMap
    (⟨(Scheme.Modules.pullback U.ι).obj L,
      Stacks.InvertiblePullback.isInvertibleModule_pullback U.ι L,
      fun i => pullbackGlobalSections U.ι L (σ i), generatesStalks_baseFreeOpen σ⟩ :
        Stacks.ProjectiveSpaceModuli.GeneratingTuple U m) _ (U.ι ≫ f) (specK (k := k) K) r
    (UK.ι ≫ Lefschetz.bcStruct f K) hsq' hiso
  have hP := isPullback_projectiveSpaceOverMap m (specK (k := k) K)
  refine hP.hom_ext ?_ ?_
  · have e : (inv (P ∣_ UK) ≫ V.ι ≫ qBC K q hG.over_k) ≫ projectiveSpaceOverMap m (specK K) =
        r ≫ graphMap σ f := by
      rw [Category.assoc, Category.assoc, qBC_fst, ← Category.assoc V.ι, ← hgW, Category.assoc gW,
        ← Category.assoc (inv (P ∣_ UK)), hinv, Category.assoc, hG.compat]
    rw [e]; exact h1.symm
  · have a1 : qBC K q hG.over_k ≫ pullback.fst (terminal.from (Spec (CommRingCat.of K)))
        (terminal.from (projectiveSpaceAtUniverse.{u} m)) = P ≫ Lefschetz.bcStruct f K :=
      (qBC_snd K q hG.over_k).trans (bcMapEq_snd K p (g := f) (h' := p ≫ f) rfl).symm
    have a2 : graphMap (L := Lefschetz.bcModule f K L) (fun i => bcΓ K f L (σ i))
        (Lefschetz.bcStruct f K) ≫ pullback.fst (terminal.from (Spec (CommRingCat.of K)))
        (terminal.from (projectiveSpaceAtUniverse.{u} m)) = UK.ι ≫ Lefschetz.bcStruct f K :=
      Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ _ _
    rw [a2, Category.assoc, Category.assoc, a1, ← Category.assoc V.ι, ← morphismRestrict_ι,
      Category.assoc, IsIso.inv_hom_id_assoc]

/-- **The base change of a normalised graph closure is the normalised graph closure of the
base-changed sections** (`X'` is geometrically integral since it is birational to `X`; normality,
properness and finiteness of `(p, q)` are stable; `X_K ∖ B_K = (X ∖ B)_K`). -/
theorem isGraphClosure_bc (hX : NPVar X k f) (hG : IsGraphClosure σ f X' p q)
    (hU : (baseFreeOpen σ : Set X).Nonempty) :
    IsGraphClosure (L := Lefschetz.bcModule f K L) (fun i => bcΓ K f L (σ i))
      (Lefschetz.bcStruct f K) (Bertini.baseChange (p ≫ f) K) (Lefschetz.bcMap (f := f) K p)
      (qBC K q hG.over_k) := by
  haveI : CharZero k := hX.charZero
  haveI : IsNormal X' := isNormal_of_isNormalScheme hG.isNormal
  have hpK := isPullback_bcMapEq (k := k) K p (g := f) (h' := p ≫ f) rfl
  have hP := isPullback_projectiveSpaceOverMap m (specK (k := k) K)
  have hqK : IsPullback (qBC K q hG.over_k) (Lefschetz.bcProj (p ≫ f) K)
      (projectiveSpaceOverMap m (specK (k := k) K)) q :=
    KLOS.Ji.BC.isPullback_of_lift hP q hG.over_k (qBC_fst K q hG.over_k) (qBC_snd K q hG.over_k)
  have hover : qBC K q hG.over_k ≫ projectiveSpaceOver m (Spec (.of K)) ↘ Spec (.of K) =
      Lefschetz.bcMap (f := f) K p ≫ Lefschetz.bcStruct f K := by
    rw [qBC_snd]; exact (bcMapEq_snd K p (g := f) (h' := p ≫ f) rfl).symm
  have hiso : IsIso (Lefschetz.bcMap (f := f) K p ∣_ baseFreeOpen (L := Lefschetz.bcModule f K L)
      (fun i => bcΓ K f L (σ i))) := by
    haveI := hG.isIso_over
    refine KLOS.Ji.BC.isIso_morphismRestrict_of_isPullback hpK (baseFreeOpen σ) _ ?_
    intro x hx
    show Lefschetz.bcProj f K x ∈ (baseLocus σ)ᶜ
    intro hb
    apply hx
    show x ∈ baseLocus (L := Lefschetz.bcModule f K L) (fun i => bcΓ K f L (σ i))
    rw [baseLocus_bc]; exact hb
  have hmap := KLOS.Ji.BC.isPullback_pullback_map (IsPullback.of_hasPullback f (specK (k := k) K))
    hP
  have hlift := KLOS.Ji.BC.isPullback_of_lift hmap (pullback.lift p q (by exact hG.over_k.symm))
    (h' := p ≫ f) (by erw [pullback.lift_fst_assoc])
    (l := pullback.lift (Lefschetz.bcMap (f := f) K p) (qBC K q hG.over_k) (by exact hover.symm))
    (by
      refine pullback.hom_ext ?_ ?_
      · erw [Category.assoc, pullback.map_fst, pullback.lift_fst_assoc, Category.assoc,
          pullback.lift_fst, pullback.lift_fst]
      · erw [Category.assoc, pullback.map_snd, pullback.lift_snd_assoc, Category.assoc,
          pullback.lift_snd]
        exact qBC_fst K q hG.over_k) (by
      erw [pullback.lift_fst_assoc]
      exact bcMapEq_snd K p (g := f) (h' := p ≫ f) rfl)
  haveI := hiso
  refine ⟨isIntegral_graphClosure_bc K hX hG hU, ?_, ?_, ?_, hiso, graphClosure_bc_compat K hX hG,
    hover, ?_⟩
  · haveI : AlgebraicGeometry.IsNormal (Bertini.baseChange (p ≫ f) K) :=
      KLOS.Bertini.Conn.isNormal_pullback (p ≫ f) K
    exact isNormalScheme_of_isNormal _
  · exact MorphismProperty.of_isPullback (P := @IsProper) hpK.flip hG.isProper_p
  · exact MorphismProperty.of_isPullback (P := @IsProper) hqK.flip hG.isProper_q
  · exact MorphismProperty.of_isPullback (P := @IsFinite) hlift.flip hG.finite_pq

/-- A finite closed subset of `X` (consisting of closed points with finite residue fields over `k`)
has finite preimage in `X_K` (the fibre over `x` is `Spec (κ(x) ⊗_k K)`, a finite `K`-scheme). -/
theorem finite_preimage_bc [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f) {B : Set X}
    (hB : IsClosed B) (hfin : B.Finite) : (Lefschetz.bcProj f K ⁻¹' B).Finite := by
  haveI := hX.isProper
  exact KLOS.Ji.BC.finite_preimage_baseChange (algebraMap k K) f hB hfin

/-- Regularity ascends along `X_K → X` (char `0`: field extensions are regular morphisms). -/
theorem isRegularLocalRing_stalk_bc [CharZero k] (hX : NPVar X k f) (x : Bertini.baseChange f K)
    (hx : IsRegularLocalRing (X.presheaf.stalk (Lefschetz.bcProj f K x))) :
    IsRegularLocalRing ((Bertini.baseChange f K).presheaf.stalk x) := by
  haveI : LocallyOfFiniteType f := (hX.isProper).toLocallyOfFiniteType
  haveI : PerfectField k := PerfectField.ofCharZero
  exact KLOS.Ji.BC.isRegularLocalRing_stalk_baseChange f x hx

end BCFacts


