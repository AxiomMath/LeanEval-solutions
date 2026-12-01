module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.BaseChange
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Factorization
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadB3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIMonomial
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Veronese
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.BaseChange
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.PullbackUniverse

set_option maxSynthPendingDepth 3

/-!
# Helpers for `KernelExtBCD.lean`: transport of sections along an isomorphism of line bundles
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.BC

variable {X : Scheme.{u}} {L L' : X.Modules}
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L']
  [IsInvertibleModule X L] [IsInvertibleModule X L']

theorem baseLocus_of_iso (e : L ≅ L') {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤)) :
    KLOS.Ji.baseLocus (fun i => e.hom.app ⊤ (σ i)) = KLOS.Ji.baseLocus σ := by
  ext x
  simp only [KLOS.Ji.baseLocus, Set.mem_setOf_eq]
  refine forall_congr' fun i => ?_
  have h0 := Stacks.Ample.nonvanishingLocus_congr e (σ i)
  have h1 := mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L' (e.hom.app ⊤ (σ i)) x
  have h2 := mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L (σ i) x
  rw [h0] at h1
  exact not_iff_not.mp (h1.symm.trans h2)

theorem baseFreeOpen_of_iso (e : L ≅ L') {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤)) :
    KLOS.Ji.baseFreeOpen (fun i => e.hom.app ⊤ (σ i)) = KLOS.Ji.baseFreeOpen σ :=
  TopologicalSpace.Opens.ext (by simp [KLOS.Ji.baseFreeOpen, baseLocus_of_iso])

theorem toProjectiveSpaceOver_congr_iso {Y S : Scheme.{u}} {M M' : Y.Modules}
    [IsInvertibleModule Y M] [IsInvertibleModule Y M'] {n : ℕ} (β : M ≅ M')
    (s : Fin (n + 1) → Γ(M, ⊤)) (s' : Fin (n + 1) → Γ(M', ⊤))
    (hs : Stacks.ProjectiveFromSections.GeneratesStalks s)
    (hs' : Stacks.ProjectiveFromSections.GeneratesStalks s')
    (h : ∀ i, β.hom.app ⊤ (s i) = s' i) (g : Y ⟶ S) :
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs g =
      Stacks.ProjectiveFromSections.toProjectiveSpaceOver s' hs' g := by
  have key : Stacks.ProjectiveFromSections.toProjectiveSpaceAtUniverse s hs =
      Stacks.ProjectiveFromSections.toProjectiveSpaceAtUniverse s' hs' := by
    rw [← Stacks.ProjectiveSpaceModuli.pointsEquiv_symm_mk' s hs,
      ← Stacks.ProjectiveSpaceModuli.pointsEquiv_symm_mk' s' hs']
    exact congrArg _ (Quotient.sound ⟨β, h⟩)
  unfold Stacks.ProjectiveFromSections.toProjectiveSpaceOver
  rw [key]

theorem graphMap_open_of_iso (e : L ≅ L') {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤)) {k : Type u}
    [Field k] (f : X ⟶ Spec (.of k)) (W : X.Opens)
    (hs : Stacks.ProjectiveFromSections.GeneratesStalks (L := (Scheme.Modules.pullback W.ι).obj L)
      (fun i => AlgebraicGeometry.pullbackGlobalSections W.ι L (σ i)))
    (hs' : Stacks.ProjectiveFromSections.GeneratesStalks (L := (Scheme.Modules.pullback W.ι).obj L')
      (fun i => AlgebraicGeometry.pullbackGlobalSections W.ι L' (e.hom.app ⊤ (σ i)))) :
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver (L := (Scheme.Modules.pullback W.ι).obj L')
      (fun i => AlgebraicGeometry.pullbackGlobalSections W.ι L' (e.hom.app ⊤ (σ i))) hs'
      (W.ι ≫ f) =
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver (L := (Scheme.Modules.pullback W.ι).obj L)
      (fun i => AlgebraicGeometry.pullbackGlobalSections W.ι L (σ i)) hs (W.ι ≫ f) := by
  haveI := Stacks.InvertiblePullback.isInvertibleModule_pullback W.ι L
  haveI := Stacks.InvertiblePullback.isInvertibleModule_pullback W.ι L'
  refine (toProjectiveSpaceOver_congr_iso ((Scheme.Modules.pullback W.ι).mapIso e).symm _ _ hs' hs
    (fun i => ?_) _)
  show ((Scheme.Modules.pullback W.ι).map e.inv).app ⊤ _ = _
  rw [Stacks.Chow.SectionZeroScheme.pullback_map_app_pullbackGlobalSections]
  congr 1
  have := AlgebraicGeometry.SectionsEqualizer.moduleIso_hom_inv_app e.symm (σ i)
  exact this

theorem isGraphClosure_of_iso' (e : L ≅ L') {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤)) {k : Type u}
    [Field k] {f : X ⟶ Spec (.of k)} {X' : Scheme.{u}} {p : X' ⟶ X}
    {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}
    (hG : KLOS.Ji.IsGraphClosure (L := L) σ f X' p q) :
    KLOS.Ji.IsGraphClosure (L := L') (fun i => e.hom.app ⊤ (σ i)) f X' p q := by
  have hU := baseFreeOpen_of_iso e σ
  have hiso : IsIso (p ∣_ KLOS.Ji.baseFreeOpen (fun i => e.hom.app ⊤ (σ i))) := by
    rw [hU]; exact hG.isIso_over
  refine ⟨hG.isIntegral, hG.isNormal, hG.isProper_p, hG.isProper_q, hiso, ?_, hG.over_k,
    hG.finite_pq⟩
  have key : ∀ (W : X.Opens) (hW : W = KLOS.Ji.baseFreeOpen σ) [IsIso (p ∣_ W)]
      (hs' : Stacks.ProjectiveFromSections.GeneratesStalks
        (L := (Scheme.Modules.pullback W.ι).obj L')
        (fun i => AlgebraicGeometry.pullbackGlobalSections W.ι L' (e.hom.app ⊤ (σ i)))),
      (inv (p ∣_ W)) ≫ (p ⁻¹ᵁ W).ι ≫ q =
        Stacks.ProjectiveFromSections.toProjectiveSpaceOver
          (L := (Scheme.Modules.pullback W.ι).obj L')
          (fun i => AlgebraicGeometry.pullbackGlobalSections W.ι L' (e.hom.app ⊤ (σ i))) hs'
          (W.ι ≫ f) := by
    intro W hW _ hs'
    subst hW
    rw [graphMap_open_of_iso e σ f _ (KLOS.Ji.generatesStalks_baseFreeOpen σ) hs']
    exact hG.compat
  exact key _ hU _

section Assembly

open Stacks.Bertini

/-- A morphism of modules induces a `K`-linear map on global sections over `K`. -/
def mapSecₗ {K : Type u} [Field K] {Z : Scheme.{u}} (h : Z ⟶ Spec (.of K)) {A B : Z.Modules}
    (φ : A ⟶ B) : globalSections K h A →ₗ[K] globalSections K h B where
  toFun x := Scheme.Modules.Hom.app φ ⊤ x
  map_add' x y := map_add (ConcreteCategory.hom (Scheme.Modules.Hom.app φ ⊤))
      (show Γ(A, ⊤) from x) (show Γ(A, ⊤) from y)
  map_smul' c x := by
    let x' : Γ(A, ⊤) := x
    let r : Γ(Z, ⊤) := Stacks.Bertini.baseRingHom K h c
    show Scheme.Modules.Hom.app φ ⊤ (r • x' : Γ(A, ⊤)) = _
    rw [Scheme.Modules.Hom.app_smul]
    rfl

section Mono

variable {Y X' : Scheme.{u}} (g : Y ⟶ X') (M : X'.Modules) [IsInvertibleModule X' M]
  [IsInvertibleModule Y ((Scheme.Modules.pullback g).obj M)]

/-- **Monomials of the pulled-back sections are pulled-back monomials**: every degree-`n` monomial
in the sections `g^* sᵢ` of `g^* M` is the pull-back (transported by the comparison
`g^*(M^n) ≅ (g^*M)^n`) of a degree-`n` monomial in the `sᵢ`.  (The comparison is multiplicative
(`pullbackTensorPowModuleIso_tensorPowModuleAddIso`) and carries the pull-back of a section of
`M^n ⊗ M^m` to the product of the pull-backs.) -/
theorem exists_mono_of_pullback_mono {N : ℕ} (s : Fin (N + 1) → Γ(M, ⊤)) (n : ℕ)
    (u' : Γ(tensorPowModule Y ((Scheme.Modules.pullback g).obj M) (n : ℤ), ⊤))
    (hu' : KLOS.Ji.IsMonomial (L₀ := (Scheme.Modules.pullback g).obj M)
      (fun i => AlgebraicGeometry.pullbackGlobalSections g M (s i)) n u') :
    ∃ u, KLOS.Ji.IsMonomial s n u ∧ u' = Stacks.NonvanishingPullback.pullbackPowSection g M n u := by
  have hres : ∀ t : Γ(M, ⊤), KLOS.resSec g M t = AlgebraicGeometry.pullbackGlobalSections g M t :=
    fun t => (AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_unit g M t).symm
  have hfun : (fun i => KLOS.resSec g M (s i)) =
      fun i => AlgebraicGeometry.pullbackGlobalSections g M (s i) := funext fun i => hres _
  obtain ⟨u₀, hm, h⟩ := KLOS.Ji.CIA.pullbackTensorPow_exists_monomial' M g s n u' (by rw [hfun]; exact hu')
  refine ⟨u₀, hm, ?_⟩
  have hres' : ∀ (F : X'.Modules) (t : Γ(F, ⊤)),
      KLOS.resSec g F t = AlgebraicGeometry.pullbackGlobalSections g F t :=
    fun F t => (AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_unit g F t).symm
  have h2 := hres' (tensorPowModule X' M (n : ℤ)) u₀
  rw [Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection] at h2
  rw [h]
  unfold Stacks.NonvanishingPullback.pullbackPowSection
  exact congrArg _ h2

end Mono

section Veronese

open Stacks.ProjectiveFromSections

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀]

theorem isPullback_bc (f : X ⟶ Spec (.of k)) (K : Type u) [Field K] [Algebra k K] :
    IsPullback (Lefschetz.bcProj f K) (Lefschetz.bcStruct f K) f
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
  IsPullback.of_hasPullback _ _

/-- The base change of a closed embedding given by sections of `L₀` is the closed embedding given
by the pulled-back sections of `L₀_K`. -/
theorem bc_closedImmersion {N : ℕ} (s : Fin (N + 1) → Γ(L₀, ⊤)) (hs : GeneratesStalks s)
    (hci : IsClosedImmersion (toProjectiveSpaceOver s hs f)) :
    ∃ hs' : GeneratesStalks (L := Lefschetz.bcModule f K L₀)
        (fun i => AlgebraicGeometry.pullbackGlobalSections (Lefschetz.bcProj f K) L₀ (s i)),
      IsClosedImmersion (toProjectiveSpaceOver (L := Lefschetz.bcModule f K L₀)
        (fun i => AlgebraicGeometry.pullbackGlobalSections (Lefschetz.bcProj f K) L₀ (s i)) hs'
        (Lefschetz.bcStruct f K)) := by
  haveI := Stacks.InvertiblePullback.isInvertibleModule_pullback (Lefschetz.bcProj f K) L₀
  have hs' := AlgebraicGeometry.generatesStalks_pullbackGlobalSections' (Lefschetz.bcProj f K) L₀ s hs
  refine ⟨hs', ?_⟩
  exact MorphismProperty.of_isPullback
    (isPullback_toProjectiveSpaceOver s hs f (isPullback_bc f K) hs').flip hci

end Veronese

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀] {d : ℕ}
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]

theorem exists_bc_linSys' (hX : KLOS.NPVar X k f)
    (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ)))
    (hV : KLOS.Ji.ContainsVeronese f L₀ d V) :
    ∃ (e : Lefschetz.bcModule f K (tensorPowModule X L₀ (d : ℤ)) ≅
        tensorPowModule (Bertini.baseChange f K) (Lefschetz.bcModule f K L₀) (d : ℤ))
      (VK : KLOS.Bertini.LinSys (Lefschetz.bcStruct f K)
        (tensorPowModule (Bertini.baseChange f K) (Lefschetz.bcModule f K L₀) (d : ℤ)))
      (ι : V →ₛₗ[algebraMap k K] VK),
      Module.Finite K VK ∧ KLOS.Ji.ContainsVeronese (Lefschetz.bcStruct f K)
        (Lefschetz.bcModule f K L₀) d VK ∧ Submodule.span K (Set.range ι) = ⊤ ∧
      ∀ s : V, KLOS.Bertini.sec (ι s) =
        e.hom.app ⊤ (Lefschetz.bcSec f K _ (s : Stacks.Bertini.globalSections k f _)) := by
  haveI := hX.isProper
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) :=
    KLOS.Ji.finiteDimensional_globalSections f _
  let e := Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso (Lefschetz.bcProj f K) L₀ d
  let Ψ : Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ)) →ₛₗ[algebraMap k K]
      Stacks.Bertini.globalSections K (Lefschetz.bcStruct f K)
        (tensorPowModule (Bertini.baseChange f K) (Lefschetz.bcModule f K L₀) (d : ℤ)) :=
    (mapSecₗ (Lefschetz.bcStruct f K) e.hom).comp (KLOS.Ji.bcSecₗ f _)
  let VK : KLOS.Bertini.LinSys (Lefschetz.bcStruct f K)
      (tensorPowModule (Bertini.baseChange f K) (Lefschetz.bcModule f K L₀) (d : ℤ)) :=
    Submodule.span K (Set.range fun s : V => Ψ s)
  have hmem : ∀ s : V, Ψ s ∈ VK := fun s => Submodule.subset_span ⟨s, rfl⟩
  refine ⟨e, VK, (Ψ.comp V.subtype).codRestrict VK hmem, ?_, ?_, ?_, fun s => rfl⟩
  · -- finiteness
    obtain ⟨S, hS⟩ := (Module.finite_def.1 (inferInstance : Module.Finite k V))
    have hle : VK ≤ Submodule.span K ((fun s : V => Ψ s) '' (S : Set V)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s, rfl⟩
      have hs : s ∈ Submodule.span k (S : Set V) := by rw [hS]; exact Submodule.mem_top
      refine Submodule.span_induction (p := fun (s : V) _ => Ψ s ∈ Submodule.span K
        ((fun s : V => Ψ s) '' (S : Set V))) (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩)
        ?_ (fun x y _ _ hx hy => ?_) (fun c x _ hx => ?_) hs
      · simp
      · simpa [map_add] using Submodule.add_mem _ hx hy
      · simpa [map_smulₛₗ, Algebra.smul_def] using Submodule.smul_mem _ (algebraMap k K c) hx
    have hge : Submodule.span K ((fun s : V => Ψ s) '' (S : Set V)) ≤ VK :=
      Submodule.span_mono (by rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩)
    have hfg : VK.FG := by
      rw [le_antisymm hle hge]
      exact Submodule.fg_span ((Finset.finite_toSet S).image _)
    exact Module.Finite.iff_fg.mpr hfg
  · -- Veronese
    obtain ⟨N, s, hs, hci, hVer⟩ := hV
    obtain ⟨hs', hci'⟩ := bc_closedImmersion (K := K) L₀ s hs hci
    refine ⟨N, fun i => AlgebraicGeometry.pullbackGlobalSections (Lefschetz.bcProj f K) L₀ (s i),
      hs', hci', ?_⟩
    refine Submodule.span_le.2 ?_
    rintro t ⟨u', hmono, ht⟩
    obtain ⟨u, hu, rfl⟩ := exists_mono_of_pullback_mono (Lefschetz.bcProj f K) L₀ s d u' hmono
    rw [ht]
    have huV : (show Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ)) from u) ∈ V :=
      hVer (Submodule.subset_span ⟨u, hu, rfl⟩)
    refine Submodule.subset_span ⟨⟨_, huV⟩, ?_⟩
    show Scheme.Modules.Hom.app e.hom ⊤ (AlgebraicGeometry.pullbackGlobalSections _ _ _) = _
    unfold Stacks.NonvanishingPullback.pullbackPowSection
    rw [Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection]
  · -- spanning
    refine Submodule.map_injective_of_injective VK.subtype_injective ?_
    rw [Submodule.map_span, Submodule.map_subtype_top]
    rw [← Set.range_comp]
    rfl

end Assembly

end KLOS.Ji.BC

end
