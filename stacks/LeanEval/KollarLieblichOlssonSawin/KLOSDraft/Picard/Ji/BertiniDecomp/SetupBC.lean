module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.BaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Descent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadV0Mon
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.VeryAmple
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
public import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.FibreSectionToolkit

set_option maxSynthPendingDepth 3

/-!
# Base change of the setup `Setup213` to an extension field `K ⊇ k`

`exists_setup213_bc` (used for the descent `k̄ → k` of `dim_badTan_le` and in `Bertini.lean`).  This
file must not import `KernelExt` (cycle); it uses only `KernelExtBCA` (`KLOS.Ji.BC.*`).

Pieces (each a separate lemma):
* `bcPow`: the semilinear pull-back `Γ(X, L₀^d) → Γ(X_K, (L_K)^d)`, `bcSys V` its `K`-span;
* `Setup213` fields of `bcSys V`;
* `finrank_bcSys`, `bcPow_injective` (flat base change);
* `locus_bcPow` (`Z(φ w) = π⁻¹ Z(w)`), `bcPow_mem_tanSub`, regularity of closed points over closed
  regular points, and the `badTan` inclusion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Ji

section BCPow

theorem appTop_bcProj_baseRingHom' {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (K : Type u) [Field K] [Algebra k K] (c : k) :
    (Lefschetz.bcProj f K).appTop (Stacks.Bertini.baseRingHom k f c) =
      Stacks.Bertini.baseRingHom K (Lefschetz.bcStruct f K) (algebraMap k K c) := by
  have hsq : Lefschetz.bcProj f K ≫ f =
      Lefschetz.bcStruct f K ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) :=
    pullback.condition
  have h1 : (Lefschetz.bcProj f K).appTop (Stacks.Bertini.baseRingHom k f c) =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (Lefschetz.bcProj f K ≫ f).appTop).hom c := rfl
  rw [h1, hsq, Scheme.Hom.comp_appTop]
  have h2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k K))
  have h3 : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap k K))).appTop ≫
        (Lefschetz.bcStruct f K).appTop).hom c =
      (Lefschetz.bcStruct f K).appTop.hom
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          (Spec.map (CommRingCat.ofHom (algebraMap k K))).appTop).hom c) := rfl
  rw [h3, ← h2]
  rfl

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (K : Type u) [Field K] [Algebra k K]

/-- Pull-back of global sections of any module along `X_K → X`, semilinear over `k → K`. -/
def bcSecSL (M : X.Modules) : Stacks.Bertini.globalSections k f M →ₛₗ[algebraMap k K]
    Stacks.Bertini.globalSections K (Lefschetz.bcStruct f K)
      ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M) where
  toFun s := AlgebraicGeometry.pullbackGlobalSections (Lefschetz.bcProj f K) M s
  map_add' x y :=
    map_add (ConcreteCategory.hom (pullbackGlobalSections (Lefschetz.bcProj f K) M)) x y
  map_smul' c x := by
    let x' : Γ(M, ⊤) := x
    let r : Γ(X, ⊤) := Stacks.Bertini.baseRingHom k f c
    have key := AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul
      (Lefschetz.bcProj f K) M r x'
    show pullbackGlobalSections (Lefschetz.bcProj f K) M (r • x' : Γ(M, ⊤)) = _
    rw [key]
    have h := appTop_bcProj_baseRingHom' f K c
    rw [h]
    rfl

open Stacks.AlgebraicGeometry.SectionsBaseChange in
/-- **Flat base change of `H⁰` over a field (basis form).**  If `X` is qcqs over `k`, `M` is
quasi-coherent and `b` is a `k`-basis of `Γ(X, M)`, then the pull-backs of `b` form a `K`-basis of
`Γ(X_K, M_K)`. -/
theorem exists_basis_bcSecSL (M : X.Modules) [M.IsQuasicoherent] [CompactSpace X]
    [QuasiSeparatedSpace X] {ι : Type*}
    (b : Module.Basis ι k (Stacks.Bertini.globalSections k f M)) :
    ∃ b' : Module.Basis ι K (Stacks.Bertini.globalSections K (Lefschetz.bcStruct f K)
        ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M)),
      ∀ i, b' i = bcSecSL f K M (b i) := by
  classical
  let q : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have H : IsPullback (Lefschetz.bcProj f K) (Lefschetz.bcStruct f K) f q :=
    IsPullback.of_hasPullback _ _
  have hflat : Flat q := by
    obtain ⟨h1, -⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap k K))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
    exact h1
  haveI : IsAffine (Spec (.of k)) := inferInstance
  obtain ⟨e, he⟩ := by
    letI := baseAlgebra q
    letI := baseModule f M ⊤
    letI := baseModule (Lefschetz.bcProj f K ≫ f)
      ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M) ⊤
    letI := baseModule (Lefschetz.bcStruct f K)
      ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M) ⊤
    haveI := baseTower H ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M) ⊤
    exact exists_linearEquiv_sections_baseChange H M
  letI := baseAlgebra q
  letI : Module Γ(Spec (.of k), ⊤) (Stacks.Bertini.globalSections k f M) := baseModule f M ⊤
  letI : Module Γ(Spec (.of k), ⊤) (Stacks.Bertini.globalSections K (Lefschetz.bcStruct f K)
      ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M)) :=
    baseModule (Lefschetz.bcProj f K ≫ f) ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M) ⊤
  letI : Module Γ(Spec (.of K), ⊤) (Stacks.Bertini.globalSections K (Lefschetz.bcStruct f K)
      ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M)) :=
    baseModule (Lefschetz.bcStruct f K) ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M) ⊤
  haveI : IsScalarTower Γ(Spec (.of k), ⊤) Γ(Spec (.of K), ⊤) (Stacks.Bertini.globalSections K
      (Lefschetz.bcStruct f K) ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M)) :=
    baseTower H ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M) ⊤
  letI : Module Γ(Spec (.of k), ⊤) Γ(M, ⊤) := baseModule f M ⊤
  letI : Module Γ(Spec (.of k), ⊤) Γ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M, ⊤) :=
    baseModule (Lefschetz.bcProj f K ≫ f) ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M) ⊤
  letI : Module Γ(Spec (.of K), ⊤) Γ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M, ⊤) :=
    baseModule (Lefschetz.bcStruct f K) ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M) ⊤
  haveI : IsScalarTower Γ(Spec (.of k), ⊤) Γ(Spec (.of K), ⊤)
      Γ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M, ⊤) :=
    baseTower H ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M) ⊤
  let σ : Γ(Spec (.of k), ⊤) ≃+* k := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let τ : Γ(Spec (.of K), ⊤) ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  let b1 : Module.Basis ι Γ(Spec (.of k), ⊤) (Stacks.Bertini.globalSections k f M) :=
    b.mapCoeffs σ.symm (fun c x => by
    have hr : (f.appLE ⊤ ⊤ (le_preimage_top f ⊤)).hom (σ.symm c) =
        Stacks.Bertini.baseRingHom k f c := by
      rw [Stacks.AlgebraicGeometry.PicardBaseChange.appLE_top_top]
      rfl
    let x' : Γ(M, ⊤) := x
    exact congrArg (fun r : Γ(X, ⊤) => r • x') hr)
  let ρ : (Stacks.Bertini.globalSections k f M) →ₗ[Γ(Spec (.of k), ⊤)]
      (Stacks.Bertini.globalSections K (Lefschetz.bcStruct f K)
        ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M)) :=
    (e.toLinearMap.restrictScalars Γ(Spec (.of k), ⊤)) ∘ₗ
      TensorProduct.mk Γ(Spec (.of k), ⊤) Γ(Spec (.of K), ⊤) Γ(M, ⊤) 1
  have ibc : IsBaseChange Γ(Spec (.of K), ⊤) ρ := IsBaseChange.of_equiv e (fun x => rfl)
  let b2 := ibc.basis b1
  let b3 : Module.Basis ι K (Stacks.Bertini.globalSections K (Lefschetz.bcStruct f K)
        ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M)) := b2.mapCoeffs τ (fun c x => by
    have hr : ((Lefschetz.bcStruct f K).appLE ⊤ ⊤ (le_preimage_top _ ⊤)).hom c =
        Stacks.Bertini.baseRingHom K (Lefschetz.bcStruct f K) (τ c) := by
      rw [Stacks.AlgebraicGeometry.PicardBaseChange.appLE_top_top]
      exact (congrArg (fun φ : Γ(Spec (.of K), ⊤) ⟶ Γ(Bertini.baseChange f K, ⊤) => φ.hom c)
        (Iso.hom_inv_id_assoc (Scheme.ΓSpecIso (.of K)) (Lefschetz.bcStruct f K).appTop)).symm
    let x' : Γ((Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj M, ⊤) := x
    exact (congrArg (fun r : Γ(Bertini.baseChange f K, ⊤) => r • x') hr).symm)
  refine ⟨b3, fun i => ?_⟩
  refine (Module.Basis.mapCoeffs_apply _ _ _ _).trans ?_
  rw [IsBaseChange.basis_apply]
  show e (1 ⊗ₜ[Γ(Spec (.of k), ⊤)] (b1 i)) = _
  refine (he 1 (b1 i)).trans ?_
  rw [one_smul]
  have hb1 : b1 i = b i := Module.Basis.mapCoeffs_apply _ _ _ _
  rw [hb1]
  refine (pullbackSectionsHom_top _ _ _).trans ?_
  exact (congrArg (fun φ => φ.hom (b i))
    (AlgebraicGeometry.pullbackGlobalSections_eq_unit (Lefschetz.bcProj f K) M)).symm

/-- Pull-backs of `k`-linearly independent global sections of a quasi-coherent module on a qcqs
`k`-scheme are `K`-linearly independent (flat base change of `H⁰`). -/
theorem linearIndependent_bcSecSL (M : X.Modules) [M.IsQuasicoherent] [CompactSpace X]
    [QuasiSeparatedSpace X] {ι : Type*} {u : ι → Stacks.Bertini.globalSections k f M}
    (hu : LinearIndependent k u) :
    LinearIndependent K (fun i => bcSecSL f K M (u i)) := by
  classical
  have hs : LinearIndepOn k id (Set.range u) := hu.linearIndepOn_id
  let b := Module.Basis.extend hs
  obtain ⟨b', hb'⟩ := exists_basis_bcSecSL f K M b
  let j : ι → (hs.extend (Set.subset_univ _)) := fun i =>
    ⟨u i, hs.subset_extend _ ⟨i, rfl⟩⟩
  have hj : Function.Injective j := fun a c h => hu.injective (congrArg Subtype.val h)
  have := b'.linearIndependent.comp j hj
  convert this using 1
  funext i
  simp only [Function.comp_apply, hb' (j i)]
  rw [Module.Basis.coe_extend]

/-- A morphism of modules on `Y` over `Spec K` induces a `K`-linear map on global sections. -/
def homSecₗ {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K)) {M N : Y.Modules} (e : M ⟶ N) :
    Stacks.Bertini.globalSections K g M →ₗ[K] Stacks.Bertini.globalSections K g N where
  toFun s := Scheme.Modules.Hom.app e ⊤ s
  map_add' x y := map_add (ConcreteCategory.hom (Scheme.Modules.Hom.app e ⊤)) x y
  map_smul' c x := by
    let x' : Γ(M, ⊤) := x
    let r : Γ(Y, ⊤) := Stacks.Bertini.baseRingHom K g c
    show Scheme.Modules.Hom.app e ⊤ (r • x' : Γ(M, ⊤)) = _
    rw [Scheme.Modules.Hom.app_smul]
    rfl

variable {L₀ : X.Modules} [IsInvertibleModule X L₀]

instance : IsInvertibleModule (Bertini.baseChange f K) (Lefschetz.bcModule f K L₀) :=
  inferInstanceAs (SheafOfModules.IsInvertible (Bertini.baseChange f K).presheaf
    (Bertini.baseChange f K).ringCatSheaf.2 (Lefschetz.bcModule f K L₀))

/-- Comparison of the pull-back of `L₀^d` with `(L_K)^d`. -/
def bcPowIso (d : ℕ) :
    (Scheme.Modules.pullback (Lefschetz.bcProj f K)).obj (tensorPowModule X L₀ (d : ℤ)) ≅
      tensorPowModule (Bertini.baseChange f K) (Lefschetz.bcModule f K L₀) (d : ℤ) :=
  Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso (Lefschetz.bcProj f K) L₀ d

/-- The semilinear pull-back `Γ(X, L₀^d) → Γ(X_K, (L_K)^d)`. -/
def bcPow (d : ℕ) : Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ)) →ₛₗ[algebraMap k K]
    Stacks.Bertini.globalSections K (Lefschetz.bcStruct f K)
      (tensorPowModule (Bertini.baseChange f K) (Lefschetz.bcModule f K L₀) (d : ℤ)) :=
  (homSecₗ K (Lefschetz.bcStruct f K) (bcPowIso f K (L₀ := L₀) d).hom).comp
    (bcSecSL f K (tensorPowModule X L₀ (d : ℤ)))

/-- The `K`-linear system `V_K`: the `K`-span of the pull-back of `V`. -/
def bcSys {d : ℕ} (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) :
    KLOS.Bertini.LinSys (Lefschetz.bcStruct f K)
      (tensorPowModule (Bertini.baseChange f K) (Lefschetz.bcModule f K L₀) (d : ℤ)) :=
  Submodule.span K (bcPow f K (L₀ := L₀) d '' (V : Set _))

/-- The restricted pull-back `φ : V → V_K`. -/
def bcPhi {d : ℕ} (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) :
    V →ₛₗ[algebraMap k K] bcSys f K V where
  toFun v := ⟨bcPow f K (L₀ := L₀) d v, Submodule.subset_span ⟨v, v.2, rfl⟩⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (map_smulₛₗ _ _ _)

variable {d : ℕ} {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))}

theorem span_range_bcPhi : Submodule.span K (Set.range (bcPhi f K V)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨y, hy⟩ -
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, hv, rfl⟩ := hz
    exact Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add a b ha hb ha' hb' => exact Submodule.add_mem _ ha' hb'
  | smul c a ha ha' => exact Submodule.smul_mem _ c ha'

theorem homSecₗ_injective {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K)) {M N : Y.Modules} (e : M ≅ N) :
    Function.Injective (homSecₗ K g e.hom) := fun x y h => by
  have h1 := congrArg (fun z => Scheme.Modules.Hom.app e.inv ⊤ z) h
  have key : ∀ z : Stacks.Bertini.globalSections K g M,
      Scheme.Modules.Hom.app e.inv ⊤ (Scheme.Modules.Hom.app e.hom ⊤ z) = z := fun z => by
    have := congrArg (fun φ : M ⟶ M => (Scheme.Modules.Hom.app φ ⊤).hom z) e.hom_inv_id
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at this
    exact this
  exact (key x).symm.trans (h1.trans (key y))

section QCQS

variable [QuasiCompact f] [QuasiSeparated f]

/-- Pull-backs of `k`-linearly independent sections of `L₀^d` are `K`-linearly independent. -/
theorem linearIndependent_bcPow {ι : Type*}
    {u : ι → Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))}
    (hu : LinearIndependent k u) :
    LinearIndependent K (fun i => bcPow f K (L₀ := L₀) d (u i)) := by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  haveI := Stacks.AmpleGlobalGeneration.isQuasicoherent_tensorPowModule L₀ (d : ℤ)
  have h := linearIndependent_bcSecSL f K _ hu
  exact h.map' (homSecₗ K (Lefschetz.bcStruct f K) (bcPowIso f K (L₀ := L₀) d).hom)
    (LinearMap.ker_eq_bot.mpr (homSecₗ_injective K _ _))

end QCQS

instance finiteDimensional_bcSys [FiniteDimensional k V] : FiniteDimensional K (bcSys f K V) := by
  have h : (⊤ : Submodule K (bcSys f K V)) = Submodule.span K
      (bcPhi f K V '' (Set.range (Module.finBasis k V))) := by
    rw [← span_range_bcPhi f K (V := V)]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_subset_range _ _))
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ Submodule.span k (Set.range (Module.finBasis k V)) := by
      rw [(Module.finBasis k V).span_eq]; trivial
    induction hv using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
    | zero => simpa using Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rw [map_smulₛₗ]
      exact Submodule.smul_of_tower_mem _ _ ha
  exact Module.Finite.of_fg_top (h ▸ Submodule.fg_span ((Set.finite_range _).image _))

/-- **Flat base change of `H⁰`, I** (needs `f` quasi-compact and quasi-separated): the pull-back `V → V_K` is injective; more precisely
`V ⊗_k K → Γ(X_K, L_K^d)` is injective (flat base change `Γ(X, M) ⊗_k K ≅ Γ(X_K, M_K)` for `X`
qcqs over a field; pull-back of `k`-linearly independent sections stays `K`-linearly
independent). -/
theorem bcPhi_injective [QuasiCompact f] [QuasiSeparated f] : Function.Injective (bcPhi f K V) := by
  intro x y h
  by_contra hne
  have hv : ((x - y : V) : Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) ≠ 0 :=
    fun h0 => sub_ne_zero.mpr hne (Subtype.ext h0)
  have hu : LinearIndependent k
      (fun _ : Unit => ((x - y : V) : Stacks.Bertini.globalSections k f
        (tensorPowModule X L₀ (d : ℤ)))) :=
    linearIndependent_unique_iff.mpr hv
  have h0 := (linearIndependent_bcPow f K (L₀ := L₀) hu).ne_zero ()
  apply h0
  have : bcPhi f K V (x - y) = 0 := by rw [map_sub, h, sub_self]
  exact congrArg Subtype.val this

/-- **Flat base change of `H⁰`, II**: `dim_K V_K = dim_k V`, i.e. the pull-backs of a
`k`-basis of `V` are `K`-linearly independent (flat base change, as above). -/
theorem finrank_bcSys [QuasiCompact f] [QuasiSeparated f] [FiniteDimensional k V] :
    Module.finrank K (bcSys f K V) = Module.finrank k V := by
  let b := Module.finBasis k V
  have hli : LinearIndependent K (fun i => bcPhi f K V (b i)) := by
    have h1 : LinearIndependent k (fun i => ((b i : V) : Stacks.Bertini.globalSections k f
        (tensorPowModule X L₀ (d : ℤ)))) :=
      b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    have h2 := linearIndependent_bcPow f K (L₀ := L₀) h1
    exact LinearIndependent.of_comp (bcSys f K V).subtype h2
  have hsp : ⊤ ≤ Submodule.span K (Set.range fun i => bcPhi f K V (b i)) := by
    rw [← span_range_bcPhi f K (V := V)]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ Submodule.span k (Set.range b) := by
      rw [b.span_eq]; trivial
    induction hv using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span (by obtain ⟨i, rfl⟩ := hz; exact ⟨i, rfl⟩)
    | zero => simpa using Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rw [map_smulₛₗ]
      exact Submodule.smul_of_tower_mem _ _ ha
  have bb := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis bb]
  simp

/-- **Flat base change of `H⁰`, III**: `h⁰(L_K) = h⁰(L₀)` for `X` proper over `k`. -/
theorem finrank_top_bc [IsProper f] :
    Module.finrank K (⊤ : KLOS.Bertini.LinSys (Lefschetz.bcStruct f K) (Lefschetz.bcModule f K L₀)) =
      Module.finrank k (⊤ : KLOS.Bertini.LinSys f L₀) := by
  haveI : QuasiCompact f := inferInstance
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  haveI : L₀.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L₀
  obtain ⟨b', -⟩ := exists_basis_bcSecSL f K L₀ (Module.Basis.ofVectorSpace k _)
  rw [finrank_top, finrank_top, Module.finrank_eq_nat_card_basis b',
    Module.finrank_eq_nat_card_basis (Module.Basis.ofVectorSpace k _)]

open Stacks.ProjectiveSpaceModuli in
/-- Base change of `toProjectiveSpaceAtUniverse` along a pull-back of a generating tuple. -/
theorem toProjectiveSpaceAtUniverse_pullbackTuple {Y Z : Scheme.{u}} {n : ℕ} (h : Y ⟶ Z)
    (t : GeneratingTuple Z n) :
    Stacks.ProjectiveFromSections.toProjectiveSpaceAtUniverse (pullbackTuple h t).coord
        (pullbackTuple h t).generates =
      h ≫ Stacks.ProjectiveFromSections.toProjectiveSpaceAtUniverse t.coord t.generates := by
  have h1 := pointsEquiv_symm_mk' (pullbackTuple h t).coord (pullbackTuple h t).generates
  have h2 := pointsEquiv_symm_mk' t.coord t.generates
  refine (h1.symm.trans ?_)
  rw [Equiv.symm_apply_eq]
  have h3 : pointsEquiv Z n (Stacks.ProjectiveFromSections.toProjectiveSpaceAtUniverse
      t.coord t.generates) = ⟦t⟧ := by rw [← h2]; simp
  have h4 : pointsEquiv Y n (h ≫ Stacks.ProjectiveFromSections.toProjectiveSpaceAtUniverse
      t.coord t.generates) = pullbackPoints h (pointsEquiv Z n
        (Stacks.ProjectiveFromSections.toProjectiveSpaceAtUniverse t.coord t.generates)) :=
    pointsOfHom_comp h _
  refine Eq.trans ?_ h4.symm
  rw [h3]
  rfl

/-- The monomials of the pulled-back sections are the pull-backs of the monomials. -/
theorem exists_isMonomial_bc {N : ℕ} (s : Fin (N + 1) → Γ(L₀, ⊤)) (n : ℕ)
    (u : Γ(tensorPowModule (Bertini.baseChange f K) (Lefschetz.bcModule f K L₀) (n : ℤ), ⊤))
    (hu : IsMonomial (L₀ := Lefschetz.bcModule f K L₀)
      (fun i => pullbackGlobalSections (Lefschetz.bcProj f K) L₀ (s i)) n u) :
    ∃ u₀, IsMonomial s n u₀ ∧
      Scheme.Modules.Hom.app (bcPowIso f K (L₀ := L₀) n).hom ⊤
        (pullbackGlobalSections (Lefschetz.bcProj f K) _ u₀) = u := by
  induction hu with
  | base i => exact ⟨_, IsMonomial.base i, ptpm_one_app L₀ (Lefschetz.bcProj f K) (s i)⟩
  | mul ht i ih =>
    obtain ⟨u₀, h₀, e⟩ := ih
    exact ⟨_, IsMonomial.mul h₀ i, (ptpm_mulSec L₀ (Lefschetz.bcProj f K) _ u₀ (s i)).trans
      (by unfold bcPowIso at e; erw [e] <;> rfl)⟩

/-- **Veronese system under base change** (leaf): if `V ⊇ Veronese(s, d)` for sections `s` of `L₀`
defining a closed immersion `X ↪ ℙᴺ_k`, then `V_K ⊇ Veronese(s_K, d)` for the pulled-back
sections (generation of stalks and closed immersions are stable under base change; the
monomials of `s_K` are the pull-backs of the monomials of `s`, via `bcPowIso`). -/
theorem containsVeronese_bc (h : ContainsVeronese f L₀ d V) :
    ContainsVeronese (Lefschetz.bcStruct f K) (Lefschetz.bcModule f K L₀) d (bcSys f K V) := by
  obtain ⟨N, s, hs, hci, hV⟩ := h
  let t : Stacks.ProjectiveSpaceModuli.GeneratingTuple X N :=
    Stacks.ProjectiveSpaceModuli.GeneratingTuple.mk' L₀ s hs
  let tK := Stacks.ProjectiveSpaceModuli.pullbackTuple (Lefschetz.bcProj f K) t
  refine ⟨N, tK.coord, tK.generates, ?_, ?_⟩
  · have hat : Stacks.ProjectiveFromSections.toProjectiveSpaceAtUniverse tK.coord tK.generates =
        Lefschetz.bcProj f K ≫ Stacks.ProjectiveFromSections.toProjectiveSpaceAtUniverse s hs :=
      toProjectiveSpaceAtUniverse_pullbackTuple _ t
    have hbc : IsPullback (Lefschetz.bcProj f K) (Lefschetz.bcStruct f K) f
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) := IsPullback.of_hasPullback _ _
    have hP := isPullback_liftOver_baseChange N hbc
      (Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f)
      (Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst s hs f)
    have hP' : IsPullback (Lefschetz.bcProj f K)
        (Stacks.ProjectiveFromSections.toProjectiveSpaceOver tK.coord tK.generates
          (Lefschetz.bcStruct f K))
        (Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f)
        (projectiveSpaceOverMap N (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
      have e : Stacks.ProjectiveFromSections.toProjectiveSpaceOver tK.coord tK.generates
          (Lefschetz.bcStruct f K) = Stacks.AmpleProjectiveImmersion.liftOver
            (Lefschetz.bcStruct f K) (Lefschetz.bcProj f K ≫
              Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f ≫
                projectiveSpaceOver.toIntegralAtUniverse N (Spec (.of k))) := by
        unfold Stacks.ProjectiveFromSections.toProjectiveSpaceOver
        rw [hat, Stacks.AmpleProjectiveImmersion.liftOver_snd]
      rw [e]; exact hP
    exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) hP' hci
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, hut⟩
    obtain ⟨u₀, hu₀, e⟩ := exists_isMonomial_bc f K s d u hu
    have hmem := hV (Submodule.subset_span ⟨u₀, hu₀, rfl⟩)
    rw [hut]
    exact Submodule.subset_span ⟨_, hmem, e⟩



/-- **Pull-back of sections and zero loci** (leaf): `Z(φ w) = π⁻¹ Z(w)`
(`Stacks.Divisors.zeroScheme_pullback` + compatibility of `bcPowIso` with the section). -/
theorem locus_bcPhi (w : V) :
    locus (bcPhi f K V w) = Bertini.baseChangeProj f K ⁻¹' locus w := by
  ext x
  have hiso : ∀ {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N) (s : Γ(M, ⊤)),
      Stacks.Chow.zeroSchemeOfSection Y N (Scheme.Modules.Hom.app e.hom ⊤ s) =
        Stacks.Chow.zeroSchemeOfSection Y M s := fun {Y M N} e s => by
    refine le_antisymm (Stacks.RegularSectionSequence.zeroScheme_le_zeroScheme_of_hom e.hom s) ?_
    have := Stacks.RegularSectionSequence.zeroScheme_le_zeroScheme_of_hom e.inv
      (Scheme.Modules.Hom.app e.hom ⊤ s)
    have h : Scheme.Modules.Hom.app e.inv ⊤ (Scheme.Modules.Hom.app e.hom ⊤ s) = s := by
      have h3 := congrArg (fun g => ConcreteCategory.hom (Scheme.Modules.Hom.app g ⊤) s)
        e.hom_inv_id
      simp only [Scheme.Modules.Hom.comp_app] at h3
      exact h3
    rwa [h] at this
  have h1 := congrArg (fun I => x ∈ I.support)
    ((hiso (bcPowIso f K (L₀ := L₀) d)
      (AlgebraicGeometry.pullbackGlobalSections (Lefschetz.bcProj f K)
        (tensorPowModule X L₀ (d : ℤ)) (sec w))).trans
      (Stacks.Divisors.zeroScheme_pullback (Lefschetz.bcProj f K) _ _))
  simp only [Scheme.IdealSheafData.support_comap] at h1
  unfold Bertini.locus Bertini.zeroLocus
  exact Iff.of_eq h1

open Stacks.ModuleStalk in
/-- The stalk map of a module morphism carries `𝔪ₓ² · Mₓ` into `𝔪ₓ² · Nₓ`. -/
theorem mapFun_mem_maxSqSmul {Y : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N) (y : Y)
    {z : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf y} (hz : z ∈ maxSqSmul M y) :
    Stacks.ModuleStalk.mapFun φ y z ∈ maxSqSmul N y := by
  have hle : Submodule.map (Stacks.ModuleStalk.map φ y) (maxSqSmul M y) ≤ maxSqSmul N y := by
    rw [maxSqSmul, maxSqSmul, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact hle (Submodule.mem_map_of_mem hz)

open scoped TensorProduct in
/-- Base change along a local homomorphism sends `𝔪_A² M` into `𝔪_B² (B ⊗ M)`. -/
theorem one_tmul_mem_maximalIdeal_sq_smul {A B M : Type u} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [instAlg : Algebra A B] [instLoc : IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [instMod : Module A M] {m : M}
    (hm : m ∈ IsLocalRing.maximalIdeal A ^ 2 • (⊤ : Submodule A M)) :
    (1 : B) ⊗ₜ[A] m ∈ IsLocalRing.maximalIdeal B ^ 2 • (⊤ : Submodule B (B ⊗[A] M)) := by
  refine Submodule.smul_induction_on hm ?_ ?_
  · intro r hr n _
    have hr' : algebraMap A B r ∈ IsLocalRing.maximalIdeal B ^ 2 := by
      have : algebraMap A B r ∈ Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A ^ 2) :=
        Ideal.mem_map_of_mem _ hr
      refine (Ideal.map_le_iff_le_comap.mpr ?_ : _ ≤ _) this
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      refine Ideal.pow_right_mono ?_ 2
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      simp only [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
      exact fun h => ha (IsLocalHom.map_nonunit (f := algebraMap A B) a h)
    have h2 : (1 : B) ⊗ₜ[A] (r • n) = (algebraMap A B r) • ((1 : B) ⊗ₜ[A] n) := by
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h2]
    exact Submodule.smul_mem_smul hr' trivial
  · intro x y hx hy
    rw [TensorProduct.tmul_add]
    exact Submodule.add_mem _ hx hy

open Stacks.ModuleStalk in
/-- `𝔪ₓ² · Mₓ` in the spelling of the module structure of Stacks Tag 01CB. -/
theorem mem_maxSqSmul_iff {Y : Scheme.{u}} (M : Y.Modules) (y : Y)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf y) :
    m ∈ maxSqSmul M y ↔
      letI := Stacks.SheafOfModules.TensorStalkRingedSpace.stalkModule Y.toRingedSpace M.val y
      m ∈ IsLocalRing.maximalIdeal (Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk
        Y.toRingedSpace y) ^ 2 •
        (⊤ : Submodule (Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk Y.toRingedSpace y)
          (Stacks.SheafOfModules.TensorStalkRingedSpace.grpStalk Y.toRingedSpace M.val y)) := by
  change m ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk y) ^ 2 •
    (⊤ : Submodule (Y.presheaf.stalk y)
      (TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf y)) ↔ _
  rw [← Stacks.NonvanishingPullback.stalkModule_eq_scheme M y]
  exact Iff.rfl

open Stacks.ModuleStalk in
/-- **Pull-back of `𝔪²`-germs**: if the germ of `s` at `π x'` lies in `𝔪² M`, then the germ of
`π^* s` at `x'` lies in `𝔪_{x'}² (π^* M)_{x'}`. -/
theorem Γgerm_pullbackGlobalSections_mem_maxSqSmul {X' Y : Scheme.{u}} (π : X' ⟶ Y) (M : Y.Modules)
    (s : Γ(M, ⊤)) (x' : X')
    (h : (M.presheaf.Γgerm (π.base x')).hom s ∈ maxSqSmul M (π.base x')) :
    (((Scheme.Modules.pullback π).obj M).presheaf.Γgerm x').hom (pullbackGlobalSections π M s) ∈
      maxSqSmul ((Scheme.Modules.pullback π).obj M) x' := by
  rw [Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection]
  refine (mem_maxSqSmul_iff _ x' _).mpr ?_
  have h1 := (mem_maxSqSmul_iff M _ _).mp h
  have h2 := one_tmul_mem_maximalIdeal_sq_smul
    (instAlg := Stacks.PullbackTensorIso.commStalkAlgebra π.toLRSHom.toShHom x')
    (instLoc := Stacks.NonvanishingPullback.isLocalHom_commStalkRingMap π x')
    (instMod := Stacks.SheafOfModules.TensorStalkRingedSpace.stalkModule Y.toRingedSpace M.val
      (π.base x')) h1
  have h3 := (Stacks.NonvanishingPullback.mem_ideal_smul_top_iff_of_linearEquiv
    (IsLocalRing.maximalIdeal (Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk
      X'.toRingedSpace x') ^ 2)
    (Stacks.PullbackTensorIso.pullbackStalkEquiv π.toLRSHom.toShHom x' M) _).mp h2
  exact (congrArg (fun z => z ∈
    IsLocalRing.maximalIdeal (Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk
      X'.toRingedSpace x') ^ 2 • ⊤)
    (Stacks.PullbackTensorIso.pullbackStalkEquiv_one_tmul π.toLRSHom.toShHom x' M ⊤ trivial s)).mp h3

/-- **Singular members pull back to singular members** (leaf): if `w_x ∈ 𝔪ₓ² Lₓ` and
`π x' = x` then `(φ w)_{x'} ∈ 𝔪ₓ'² L_{K,x'}` (`𝔪ₓ 𝒪_{X_K,x'} ⊆ 𝔪ₓ'` by locality of
`𝒪ₓ → 𝒪_{X_K,x'}`, stalk of the pull-back is `Lₓ ⊗ 𝒪_{X_K,x'}`). -/
theorem bcPhi_mem_tanSub {x : X} {x' : Bertini.baseChange f K} (hx : Bertini.baseChangeProj f K x' = x)
    (w : V) (hw : (w : Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) ∈
      tanSub f (tensorPowModule X L₀ (d : ℤ)) x) :
    (bcPhi f K V w : Stacks.Bertini.globalSections K (Lefschetz.bcStruct f K)
      (tensorPowModule (Bertini.baseChange f K) (Lefschetz.bcModule f K L₀) (d : ℤ))) ∈
      tanSub (Lefschetz.bcStruct f K)
        (tensorPowModule (Bertini.baseChange f K) (Lefschetz.bcModule f K L₀) (d : ℤ)) x' := by
  subst hx
  have h1 := Γgerm_pullbackGlobalSections_mem_maxSqSmul (Lefschetz.bcProj f K)
    (tensorPowModule X L₀ (d : ℤ))
    ((w : Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) :
      Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) x' hw
  have h2 := mapFun_mem_maxSqSmul (bcPowIso f K (L₀ := L₀) d).hom x' h1
  rw [Stacks.ModuleStalk.mapFun_Γgerm] at h2
  exact h2

/-- **Closed regular points lift** (leaf): for `k ⊆ K` of characteristic `0`, `f` locally of finite
type and `x ∈ X` a regular closed point, there is a closed point `x'` of `X_K` over `x`, and every
such point is regular (`X_K → X` surjective with closed points of the Jacobson scheme `X_K` over a
closed point closed; `κ(x)/k` is separable so the fibre `Spec(κ(x) ⊗_k K)` is regular and
`𝒪ₓ → 𝒪_{X_K,x'}` is flat local with regular fibre). -/
theorem exists_closed_regular_over [CharZero k] [LocallyOfFiniteType f] {x : X}
    (hx : IsClosed ({x} : Set X)) (hr : KLOS.IsRegPt x) :
    ∃ x' : Bertini.baseChange f K, Bertini.baseChangeProj f K x' = x ∧
      IsClosed ({x'} : Set (Bertini.baseChange f K)) ∧ KLOS.IsRegPt x' := by
  set π := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) with hπ
  haveI : Surjective π := inferInstance
  haveI : QuasiCompact π := inferInstance
  obtain ⟨y, hy⟩ := (inferInstance : Surjective π).surj x
  subst hy
  obtain ⟨z, hz, hzc⟩ := IsClosed.exists_closed_singleton (X := π.fiber (π y)) (S := Set.univ)
    isClosed_univ ⟨π.asFiber y, trivial⟩
  have hrange : Set.range (π.fiberι (π y)) = π ⁻¹' {(π y)} := π.range_fiberι (π y)
  have hce : Topology.IsClosedEmbedding (π.fiberι (π y)) :=
    ⟨(π.fiberι _).isEmbedding, by
      rw [hrange]; exact hx.preimage π.continuous⟩
  have hxz : π (π.fiberι (π y) z) = (π y) := by
    have : π.fiberι (π y) z ∈ Set.range (π.fiberι (π y)) := ⟨z, rfl⟩
    rw [hrange] at this; exact this
  refine ⟨π.fiberι (π y) z, hxz, ?_, ?_⟩
  · have := hce.isClosedMap _ hzc
    simpa using this
  · haveI : PerfectField k := PerfectField.ofCharZero
    exact BC.isRegularLocalRing_stalk_baseChange f _ (by rw [hxz]; exact hr)

variable {n : ℕ}

/-- `Z(w)` reducible implies `π⁻¹ Z(w)` reducible, for a surjective continuous `π`. -/
theorem not_isIrreducible_preimage {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {π : α → β} (hc : Continuous π) (hs : Function.Surjective π) {S : Set β}
    (h : ¬ IsIrreducible S) : ¬ IsIrreducible (π ⁻¹' S) := fun hI => by
  apply h
  have := hI.image π hc.continuousOn
  rwa [Set.image_preimage_eq _ hs] at this

theorem surjective_baseChangeProj [CharZero k] : Function.Surjective (Bertini.baseChangeProj f K) :=
  (inferInstance : Surjective (pullback.fst f
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))).surj

theorem continuous_baseChangeProj : Continuous (Bertini.baseChangeProj f K) :=
  (Lefschetz.bcProj f K).base.hom.continuous

/-- **`Setup213` is stable under base change** (modulo the leaves above). -/
theorem Setup213.baseChange (h : Setup213 f L₀ n d V) :
    Setup213 (Lefschetz.bcStruct f K) (Lefschetz.bcModule f K L₀) n d (bcSys f K V) := by
  haveI := h.isProper
  haveI : LocallyOfFiniteType f := h.isProper.toLocallyOfFiniteType
  refine ⟨BC.npvar_baseChange_of_npvar h.npvar, inferInstance, h.two_le, ?_,
    containsVeronese_bc f K h.veronese, h.two_le_d, ?_⟩
  · rw [← h.dim_eq]; exact BC.topologicalKrullDim_baseChange_eq f
  · rw [finrank_top_bc f K]; exact h.exc

/-- **Leaf D3a (base change of the setup; geometric half of the descent).**  For an extension
`K ⊇ k` with `Setup213 f L₀ n d V`: `X_K` with `L_K = L₀|_{X_K}` (pull-back) carries a
`K`-linear system `V_K ⊆ Γ(X_K, L_K^d)` (the `K`-span of the pull-back of `V`) satisfying
`Setup213` over `K`, together with the pull-back map `φ : V → V_K` (`k`-semilinear, injective,
`K`-span `⊤`, `dim_K V_K = dim_k V`), under which `badTan V` maps into `badTan V_K` and
`Z(φ w) = π⁻¹ Z(w)`.

For `badTan`: a closed regular point `x` of `X` with `w ∈ 𝔪ₓ² L`, `Z(w)` reducible; pick a closed
point `x'` of `X_K` over `x` (regular as `κ(x)/k` is separable, char `0`); `φ w ∈ 𝔪ₓ'²` and
`Z(φ w) = π⁻¹ Z(w)` is reducible: otherwise its image `Z(w)` under the surjective continuous `π`
would be irreducible. -/
theorem exists_setup213_bc_aux (h : Setup213 f L₀ n d V) [FiniteDimensional k V] :
    ∃ (L : (Bertini.baseChange f K).Modules) (_ : IsInvertibleModule (Bertini.baseChange f K) L)
      (V' : KLOS.Bertini.LinSys (Lefschetz.bcStruct f K) (tensorPowModule (Bertini.baseChange f K) L (d : ℤ)))
      (_ : FiniteDimensional K V') (_ : Setup213 (Lefschetz.bcStruct f K) L n d V')
      (φ : V →ₛₗ[algebraMap k K] V'), Function.Injective φ ∧
        Submodule.span K (Set.range φ) = ⊤ ∧ Module.finrank K V' = Module.finrank k V ∧
        φ '' badTan V ⊆ badTan V' ∧
        ∀ w : V, locus (φ w) = Bertini.baseChangeProj f K ⁻¹' locus w := by
  haveI := h.npvar.charZero
  haveI := h.isProper
  haveI : LocallyOfFiniteType f := h.isProper.toLocallyOfFiniteType
  refine ⟨Lefschetz.bcModule f K L₀, inferInstance, bcSys f K V, inferInstance,
    Setup213.baseChange f K h, bcPhi f K V, bcPhi_injective f K, span_range_bcPhi f K,
    finrank_bcSys f K, ?_, locus_bcPhi f K⟩
  rintro _ ⟨w, ⟨x, hx, hr, ht, hn⟩, rfl⟩
  obtain ⟨x', hx', hcl, hreg⟩ := exists_closed_regular_over f K hx hr
  exact ⟨x', hcl, hreg, bcPhi_mem_tanSub f K hx' w ht, by
    rw [locus_bcPhi]
    exact not_isIrreducible_preimage (continuous_baseChangeProj f K)
      (surjective_baseChangeProj f K) hn⟩

end BCPow

section Main

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {L₀ : X.Modules}
  [IsInvertibleModule X L₀] {n d : ℕ} {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))}
  [FiniteDimensional k V]

/-- `exists_setup213_bc_aux` with `f` implicit. -/
theorem exists_setup213_bc (h : Setup213 f L₀ n d V) (K : Type u) [Field K] [Algebra k K] :
    ∃ (L : (Bertini.baseChange f K).Modules) (_ : IsInvertibleModule (Bertini.baseChange f K) L)
      (V' : KLOS.Bertini.LinSys (Lefschetz.bcStruct f K) (tensorPowModule (Bertini.baseChange f K) L (d : ℤ)))
      (_ : FiniteDimensional K V') (_ : Setup213 (Lefschetz.bcStruct f K) L n d V')
      (φ : V →ₛₗ[algebraMap k K] V'), Function.Injective φ ∧
        Submodule.span K (Set.range φ) = ⊤ ∧ Module.finrank K V' = Module.finrank k V ∧
        φ '' badTan V ⊆ badTan V' ∧
        ∀ w : V, locus (φ w) = Bertini.baseChangeProj f K ⁻¹' locus w :=
  exists_setup213_bc_aux f K h

end Main

end KLOS.Ji

end
