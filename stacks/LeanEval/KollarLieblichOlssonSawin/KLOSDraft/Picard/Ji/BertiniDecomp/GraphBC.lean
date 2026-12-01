module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.RingTheory.TensorProduct.Nontrivial
public import Mathlib.RingTheory.Flat.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.SetupBC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCE
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCF
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphHelpers

set_option maxSynthPendingDepth 3

/-!
# Descent of geometric irreducibility along a field extension

Used for `GraphFibreGeomIrred.of_bc`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace KLOS.Ji

/-- **Geometric irreducibility descends along a field extension**: if `X' = X ×_{k₀} k₁` is
geometrically irreducible over `k₁`, then `X` is geometrically irreducible over `k₀`. -/
theorem geometricallyIrreducible_of_isPullback_field {k₀ k₁ : Type u} [Field k₀] [Field k₁]
    [Algebra k₀ k₁] {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k₀)} {g : X' ⟶ X}
    {f' : X' ⟶ Spec (.of k₁)}
    (h : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap k₀ k₁))))
    [GeometricallyIrreducible f'] : GeometricallyIrreducible f := by
  refine ⟨?_⟩
  rw [geometrically_iff_of_commRing]
  intro K _ _ Y fst snd hY
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[k₀] k₁)
  let Ω := (K ⊗[k₀] k₁) ⧸ m
  letI : Field Ω := Ideal.Quotient.field m
  let a : K →+* Ω := (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom
  let b : k₁ →+* Ω := (Ideal.Quotient.mk m).comp
    (Algebra.TensorProduct.includeRight (R := k₀) (A := K) (B := k₁)).toRingHom
  have hab : a.comp (algebraMap k₀ K) = b.comp (algebraMap k₀ k₁) := by
    ext c
    simp only [RingHom.comp_apply, a, b]
    congr 1
    simp [Algebra.TensorProduct.tmul_one_eq_one_tmul]
  let s1 : Spec (.of Ω) ⟶ Spec (.of k₁) := Spec.map (CommRingCat.ofHom b)
  let s2 : Spec (.of Ω) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom a)
  let ρ : Spec (.of K) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom (algebraMap k₀ K))
  let e : Spec (.of k₁) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom (algebraMap k₀ k₁))
  have hs : s2 ≫ ρ = s1 ≫ e := by
    simp only [s1, s2, ρ, e, ← Spec.map_comp]
    congr 1
    exact congrArg CommRingCat.ofHom hab
  have hQ := IsPullback.of_hasPullback snd s2
  have hout := (hQ.flip.paste_vert hY.flip).flip
  rw [hs] at hout
  have hX' := IsPullback.of_right' hout h
  have hirr := ‹GeometricallyIrreducible f'›.geometrically_irreducibleSpace s1 _ _ hX'
  haveI : Surjective (pullback.fst snd s2) := by
    haveI : Subsingleton (Spec (.of K)) := inferInstance
    haveI : Surjective s2 := ⟨fun x => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
    infer_instance
  exact Function.Surjective.irreducibleSpace (pullback.fst snd s2).continuous
    (pullback.fst snd s2).surjective

section Square

open Stacks.ProjectiveSpaceModuli

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  (K : Type u) [Field K] [Algebra k K]
  {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L]
  {L' : (Bertini.baseChange f K).Modules}
  [SheafOfModules.IsInvertible (Bertini.baseChange f K).sheaf.obj
    (Bertini.baseChange f K).ringCatSheaf.property L']
  [Stacks.Ample.IsInvertibleModule (Bertini.baseChange f K) L']
  (e : (Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj L ≅ L')
  {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤))

/-- The pulled-back sections `σᵢ ↦ e (π^* σᵢ)` of `L'` on `X_K`. -/
def bcSecs : Fin (m + 1) → Γ(L', ⊤) :=
  fun i => e.hom.app ⊤ (AlgebraicGeometry.pullbackGlobalSections (Lefschetz.bcProj f K) L (σ i))

/-- The base locus of the base-changed sections is the preimage of the base locus. -/
theorem baseLocus_bcSecs :
    baseLocus (bcSecs f K e σ) = Lefschetz.bcProj f K ⁻¹' baseLocus σ := by
  haveI := Stacks.InvertiblePullback.isInvertibleModule_pullback (Lefschetz.bcProj f K) L
  have h1 := BC.baseLocus_of_iso e
    (fun i => AlgebraicGeometry.pullbackGlobalSections (Lefschetz.bcProj f K) L (σ i))
  refine h1.trans ?_
  ext x
  simp only [baseLocus, Set.mem_setOf_eq, Set.mem_preimage]
  refine forall_congr' fun i => ?_
  have := congrArg (fun I => x ∈ I.support) (Stacks.Divisors.zeroScheme_pullback
    (Lefschetz.bcProj f K) L (σ i))
  simp only [Scheme.IdealSheafData.support_comap] at this
  exact (Iff.of_eq this)

theorem baseFreeOpen_bcSecs :
    baseFreeOpen (bcSecs f K e σ) = Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ := by
  ext x
  show x ∈ (baseLocus (bcSecs f K e σ))ᶜ ↔ Lefschetz.bcProj f K x ∈ (baseLocus σ)ᶜ
  rw [baseLocus_bcSecs]; rfl

open Stacks.Ample in
theorem generatesStalks_pullback_open {Y : Scheme.{u}} {M : Y.Modules}
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M] [IsInvertibleModule Y M]
    {n : ℕ} (s : Fin (n + 1) → Γ(M, ⊤)) (V : Y.Opens)
    (h : ∀ x : V, ∃ i, V.ι x ∈ nonvanishingLocus M (s i)) :
    Stacks.ProjectiveFromSections.GeneratesStalks (L := (Scheme.Modules.pullback V.ι).obj M)
      (fun i => AlgebraicGeometry.pullbackGlobalSections V.ι M (s i)) := by
  haveI := Stacks.InvertiblePullback.isInvertibleModule_pullback V.ι M
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun x => ?_
  obtain ⟨i, hi⟩ := h x
  refine ⟨i, ?_⟩
  rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen]
  rw [← Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections]
  exact hi

open Stacks.Ample in
theorem exists_mem_nonvanishingLocus_of_mem_baseFreeOpen {Y : Scheme.{u}} {M : Y.Modules}
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M] {n : ℕ}
    (s : Fin (n + 1) → Γ(M, ⊤)) {x : Y} (hx : x ∈ baseFreeOpen s) :
    ∃ i, x ∈ nonvanishingLocus M (s i) := by
  have hx : x ∉ baseLocus s := hx
  simp only [baseLocus, Set.mem_setOf_eq, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, ?_⟩
  rw [AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme]
  exact hi

theorem generatesStalks_bcSecs :
    Stacks.ProjectiveFromSections.GeneratesStalks
      (L := (Scheme.Modules.pullback (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι).obj L')
      (fun i => AlgebraicGeometry.pullbackGlobalSections
        (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι L' (bcSecs f K e σ i)) := by
  refine generatesStalks_pullback_open _ _ fun x => ?_
  have hx : (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι x ∈ baseFreeOpen (bcSecs f K e σ) := by
    rw [baseFreeOpen_bcSecs]; exact x.2
  exact exists_mem_nonvanishingLocus_of_mem_baseFreeOpen _ hx

open Stacks.ProjectiveSpaceModuli in
/-- **`graphMap` commutes with base change**: for `σ' = e (π^* σ)` the graph map of `σ'` on
`π⁻¹(U) = X_K ∖ B_K` is the base change of the graph map of `σ` along `ℙᵐ_K ⟶ ℙᵐ_k`. -/
theorem isPullback_graphMap_bcSecs :
    IsPullback (Lefschetz.bcProj f K ∣_ baseFreeOpen σ)
      (Stacks.ProjectiveFromSections.toProjectiveSpaceOver
        (L := (Scheme.Modules.pullback (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι).obj L')
        (fun i => AlgebraicGeometry.pullbackGlobalSections
          (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι L' (bcSecs f K e σ i))
        (generatesStalks_bcSecs f K e σ)
        ((Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι ≫ Lefschetz.bcStruct f K))
      (graphMap σ f)
      (projectiveSpaceOverMap m (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  classical
  haveI i0 := Stacks.InvertiblePullback.isInvertibleModule_pullback (baseFreeOpen σ).ι L
  haveI i1 := Stacks.InvertiblePullback.isInvertibleModule_pullback (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι L'
  haveI iπ := Stacks.InvertiblePullback.isInvertibleModule_pullback (Lefschetz.bcProj f K) L
  haveI i2 := Stacks.InvertiblePullback.isInvertibleModule_pullback (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι
    ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj L)
  have hs₁ : Stacks.ProjectiveFromSections.GeneratesStalks
      (L := (Scheme.Modules.pullback (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι).obj ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj L))
      (fun i => pullbackGlobalSections (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj L)
        (pullbackGlobalSections (Lefschetz.bcProj f K) L (σ i))) := by
    refine generatesStalks_pullback_open (M := (Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj L) _ (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ) fun x => ?_
    have hx : (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι x ∈ baseFreeOpen (bcSecs f K e σ) := by
      rw [baseFreeOpen_bcSecs]; exact x.2
    obtain ⟨i, hi⟩ := exists_mem_nonvanishingLocus_of_mem_baseFreeOpen _ hx
    refine ⟨i, ?_⟩
    rw [bcSecs, Stacks.Ample.nonvanishingLocus_congr] at hi
    exact hi
  let t : GeneratingTuple (baseFreeOpen σ) m := ⟨(Scheme.Modules.pullback (baseFreeOpen σ).ι).obj L, i0,
    fun i => pullbackGlobalSections (baseFreeOpen σ).ι L (σ i), generatesStalks_baseFreeOpen σ⟩
  let t'' : GeneratingTuple (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ) m := ⟨(Scheme.Modules.pullback (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι).obj L', i1,
    fun i => pullbackGlobalSections (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι L' (bcSecs f K e σ i), generatesStalks_bcSecs f K e σ⟩
  let tmid : GeneratingTuple (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ) m := ⟨(Scheme.Modules.pullback (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι).obj
    ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj L), i2,
    fun i => pullbackGlobalSections (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj L)
      (pullbackGlobalSections (Lefschetz.bcProj f K) L (σ i)), hs₁⟩
  have hsqr : ((Lefschetz.bcProj f K) ∣_ (baseFreeOpen σ)) ≫ (baseFreeOpen σ).ι = (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι ≫ (Lefschetz.bcProj f K) := morphismRestrict_ι _ _
  have h1 : Isomorphic tmid (pullbackTuple ((Lefschetz.bcProj f K) ∣_ (baseFreeOpen σ)) t) :=
    BC.isomorphic_pullbackTuple_square L σ (Lefschetz.bcProj f K) (baseFreeOpen σ).ι (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι ((Lefschetz.bcProj f K) ∣_ (baseFreeOpen σ)) hsqr i0 i2
      (generatesStalks_baseFreeOpen σ) hs₁
  have h2 : Isomorphic t'' tmid := by
    refine ⟨((Scheme.Modules.pullback (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι).mapIso e).symm, fun i => ?_⟩
    show ((Scheme.Modules.pullback (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι).map e.inv).app ⊤ _ = _
    rw [Stacks.Chow.SectionZeroScheme.pullback_map_app_pullbackGlobalSections]
    congr 1
    exact AlgebraicGeometry.SectionsEqualizer.moduleIso_hom_inv_app e.symm
      (AlgebraicGeometry.pullbackGlobalSections (Lefschetz.bcProj f K) L (σ i))
  have hpb : IsPullback ((Lefschetz.bcProj f K) ∣_ (baseFreeOpen σ)) ((Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι ≫ Lefschetz.bcStruct f K) ((baseFreeOpen σ).ι ≫ f)
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    (isPullback_morphismRestrict (Lefschetz.bcProj f K) (baseFreeOpen σ)).paste_vert (IsPullback.of_hasPullback f _)
  have hcomm := BC.toProjectiveSpaceOver_comp_projectiveSpaceOverMap t t'' ((baseFreeOpen σ).ι ≫ f)
    (Spec.map (CommRingCat.ofHom (algebraMap k K))) ((Lefschetz.bcProj f K) ∣_ (baseFreeOpen σ)) ((Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι ≫ Lefschetz.bcStruct f K)
    hpb.w (isomorphic_trans h2 h1)
  have hcomm' : Stacks.ProjectiveFromSections.toProjectiveSpaceOver
        (L := (Scheme.Modules.pullback (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι).obj L')
        (fun i => AlgebraicGeometry.pullbackGlobalSections (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι L' (bcSecs f K e σ i))
        (generatesStalks_bcSecs f K e σ) ((Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι ≫ Lefschetz.bcStruct f K) ≫
        projectiveSpaceOverMap m (Spec.map (CommRingCat.ofHom (algebraMap k K))) =
      ((Lefschetz.bcProj f K) ∣_ (baseFreeOpen σ)) ≫ graphMap σ f := hcomm
  have hfst1 : Stacks.ProjectiveFromSections.toProjectiveSpaceOver
        (L := (Scheme.Modules.pullback (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι).obj L')
        (fun i => AlgebraicGeometry.pullbackGlobalSections (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι L' (bcSecs f K e σ i))
        (generatesStalks_bcSecs f K e σ) ((Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι ≫ Lefschetz.bcStruct f K) ≫
        pullback.fst (terminal.from (Spec (CommRingCat.of K)))
          (terminal.from (projectiveSpaceAtUniverse.{u} m)) = (Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ).ι ≫ Lefschetz.bcStruct f K :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ _ _
  have hfst2 : graphMap σ f ≫ pullback.fst (terminal.from (Spec (CommRingCat.of k)))
          (terminal.from (projectiveSpaceAtUniverse.{u} m)) = (baseFreeOpen σ).ι ≫ f :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ _ _
  refine IsPullback.flip ?_
  refine IsPullback.of_right ?_ hcomm' (isPullback_projectiveSpaceOverMap m _).flip
  rw [hfst1, hfst2]
  exact hpb.flip

/-- `isPullback_graphMap_bcSecs` for an open set `W` equal to `π⁻¹(U)`. -/
theorem exists_isPullback_graphMap_bcSecs (W : (Bertini.baseChange f K).Opens)
    (hW : W = Lefschetz.bcProj f K ⁻¹ᵁ baseFreeOpen σ)
    (hs : Stacks.ProjectiveFromSections.GeneratesStalks (L := (Scheme.Modules.pullback W.ι).obj L')
      (fun i => AlgebraicGeometry.pullbackGlobalSections W.ι L' (bcSecs f K e σ i))) :
    ∃ r : (W : Scheme.{u}) ⟶ (baseFreeOpen σ : Scheme.{u}),
      IsPullback r
        (Stacks.ProjectiveFromSections.toProjectiveSpaceOver
          (L := (Scheme.Modules.pullback W.ι).obj L')
          (fun i => AlgebraicGeometry.pullbackGlobalSections W.ι L' (bcSecs f K e σ i)) hs
          (W.ι ≫ Lefschetz.bcStruct f K))
        (graphMap σ f)
        (projectiveSpaceOverMap m (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  subst hW
  exact ⟨_, isPullback_graphMap_bcSecs f K e σ⟩

end Square

section Fibre

/-- **Fibres of a base change are base changes of fibres**: for a cartesian square
`A → C`, `A → B`, `C → D`, `B → D` and `y' ∈ B`, the fibre of `A → B` over `y'` is the base change
of the fibre of `C → D` over `g y'` along `κ(g y') → κ(y')`. -/
theorem exists_isPullback_fiber {A B C D : Scheme.{u}} {r : A ⟶ C} {φ' : A ⟶ B} {φ : C ⟶ D}
    {g : B ⟶ D} (h : IsPullback r φ' φ g) (y' : B) :
    ∃ l : φ'.fiber y' ⟶ φ.fiber (g y'),
      IsPullback l (φ'.fiberToSpecResidueField y') (φ.fiberToSpecResidueField (g y'))
        (Spec.map (g.residueFieldMap y')) := by
  have s := IsPullback.of_hasPullback φ' (B.fromSpecResidueField y')
  have s' := s.paste_horiz h
  have e : Spec.map (g.residueFieldMap y') ≫ D.fromSpecResidueField (g y') =
      B.fromSpecResidueField y' ≫ g := Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g y'
  rw [← e] at s'
  have t := IsPullback.of_hasPullback φ (D.fromSpecResidueField (g y'))
  exact ⟨_, IsPullback.of_right' s' t⟩

/-- Geometric irreducibility of the fibre descends along a cartesian square. -/
theorem geometricallyIrreducible_fiber_of_isPullback {A B C D : Scheme.{u}} {r : A ⟶ C}
    {φ' : A ⟶ B} {φ : C ⟶ D} {g : B ⟶ D} (h : IsPullback r φ' φ g) (y' : B)
    (h' : GeometricallyIrreducible (φ'.fiberToSpecResidueField y')) :
    GeometricallyIrreducible (φ.fiberToSpecResidueField (g y')) := by
  obtain ⟨l, hl⟩ := exists_isPullback_fiber h y'
  letI : Algebra (D.residueField (g y')) (B.residueField y') := (g.residueFieldMap y').hom.toAlgebra
  exact geometricallyIrreducible_of_isPullback_field (k₀ := D.residueField (g y'))
    (k₁ := B.residueField y') hl

end Fibre

section Final

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  (K : Type u) [Field K] [Algebra k K]
  {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L]
  {L' : (Bertini.baseChange f K).Modules}
  [SheafOfModules.IsInvertible (Bertini.baseChange f K).sheaf.obj
    (Bertini.baseChange f K).ringCatSheaf.property L']
  [Stacks.Ample.IsInvertibleModule (Bertini.baseChange f K) L']
  (e : (Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj L ≅ L')
  {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤))

/-- **Geometric irreducibility of graph fibres descends along `K ⊇ k`**: if the fibre of
`graphMap σ'` (`σ' = e (π^* σ)`, on `X_K`) over `y'` is geometrically irreducible, then so is the
fibre of `graphMap σ` over the image of `y'` in `ℙᵐ_k`. -/
theorem geometricallyIrreducible_graphMap_fiber_bc (y' : projectiveSpaceOver m (Spec (.of K)))
    (h : GeometricallyIrreducible
      ((graphMap (L := L') (bcSecs f K e σ) (Lefschetz.bcStruct f K)).fiberToSpecResidueField y')) :
    GeometricallyIrreducible ((graphMap σ f).fiberToSpecResidueField
      (projectiveSpaceOverMap m (Spec.map (CommRingCat.ofHom (algebraMap k K))) y')) := by
  obtain ⟨r, hr⟩ := exists_isPullback_graphMap_bcSecs f K e σ (baseFreeOpen (bcSecs f K e σ))
    (baseFreeOpen_bcSecs f K e σ) (generatesStalks_baseFreeOpen _)
  exact geometricallyIrreducible_fiber_of_isPullback hr y' h

end Final

end KLOS.Ji

end
