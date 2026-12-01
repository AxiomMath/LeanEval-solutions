module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.GLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.Formula
public import StacksFrontier.AlgebraicGeometry.AmpleDimensionOne.Basic
public import StacksFrontier.AlgebraicGeometry.ResidueFieldClosedImmersion
public import StacksFrontier.AlgebraicGeometry.Algebraization.CoherentTripleTwist
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
public import StacksFrontier.AlgebraicGeometry.Curves.Models.StableModel.TwistDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.Sections893
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Restrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.Avoid

set_option maxSynthPendingDepth 3

/-!
# Facts for GA (`exists_curve_section`): the curve `C = ⋃ closure{c i}`, restriction and transfer

Everything here is a precisely stated (all proved) auxiliary fact; the assembly is in
`CurveSection.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.GProofs

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- Dimension is invariant under an embedding onto a subset. -/
theorem topKDim_eq_of_isEmbedding {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {e : α → β} (he : Topology.IsEmbedding e) {S : Set β}
    (hS : Set.range e = S) : topologicalKrullDim α = topologicalKrullDim S := by
  subst hS
  exact IsHomeomorph.topologicalKrullDim_eq _ he.toHomeomorph.isHomeomorph

theorem height_eq_closedImmersion {X C : Scheme.{u}} (j : C ⟶ X) [IsClosedImmersion j] (x : C) :
    height x = height (j x) := by
  have h1 := topologicalKrullDim_closure_singleton_eq_height x
  have h2 := topologicalKrullDim_closure_singleton_eq_height (j x)
  have hemb : Topology.IsClosedEmbedding j := IsClosedImmersion.isClosedEmbedding j
  have hS : Set.range (fun y : (closure {x} : Set C) => j y) = closure {j x} := by
    rw [← Set.image_eq_range, ← hemb.closure_image_eq, Set.image_singleton]
  have := topKDim_eq_of_isEmbedding (hemb.isEmbedding.comp Topology.IsEmbedding.subtypeVal) hS
  rw [h1, h2] at this
  exact_mod_cast this

/-- **(F1)** The reduced curve `C = ⋃ closure{c i}`: an ideal sheaf `I` on `X` (the vanishing ideal
of the union) with `I.subscheme` reduced, proper over `k`, the points of `I.subscheme` of coheight
`0` (generic points of components) of height `1`, support `⋃ closure{c i}`, and generic points
`c' i` over `c i`, which are exactly the coheight-`0` points. Proof: `vanishingIdeal` of the union;
height is preserved by closed immersions; the `c i` have pairwise incomparable closures as all
have `height = 1`. -/
theorem exists_curveIdeal {ι : Type} [Finite ι]
    (c : ι → X) (hc : ∀ i, height (c i) = 1) :
    ∃ (I : X.IdealSheafData) (c' : ι → I.subscheme),
      IsReduced I.subscheme ∧
      (∀ x : I.subscheme, coheight x = 0 → height x = 1) ∧
      (I.support : Set X) = ⋃ i, closure {c i} ∧ (∀ i, I.subschemeι (c' i) = c i) ∧
      (∀ i, coheight (c' i) = 0) ∧ (∀ x : I.subscheme, coheight x = 0 → ∃ i, x = c' i) := by
  let Z : TopologicalSpace.Closeds X :=
    ⟨⋃ i, closure {c i}, isClosed_iUnion_of_finite fun i => isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have hsupp : (I.support : Set X) = ⋃ i, closure {c i} :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal Z
  have hrange : Set.range I.subschemeι = ⋃ i, closure {c i} := by
    rw [Scheme.IdealSheafData.range_subschemeι, hsupp]
  have hex : ∀ i, ∃ y, I.subschemeι y = c i := fun i => by
    have : c i ∈ Set.range I.subschemeι := by
      rw [hrange]; exact Set.mem_iUnion.2 ⟨i, subset_closure rfl⟩
    exact this
  choose c' hc' using hex
  have hH : ∀ y, height y = height (I.subschemeι y) := height_eq_closedImmersion _
  have hinj : Function.Injective I.subschemeι := I.subschemeι.isEmbedding.injective
  have hle : ∀ y z : I.subscheme, y ≤ z ↔ I.subschemeι y ≤ I.subschemeι z := fun y z => by
    rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
    exact (I.subschemeι.isEmbedding.isInducing.specializes_iff).symm
  -- a maximal point is some `c' i`
  have hmax : ∀ x : I.subscheme, coheight x = 0 → ∃ i, x = c' i := by
    intro x hx
    have hmx : IsMax x := Order.coheight_eq_zero.1 hx
    have hmem : I.subschemeι x ∈ Set.range I.subschemeι := ⟨x, rfl⟩
    rw [hrange] at hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
    refine ⟨i, ?_⟩
    have h1 : x ≤ c' i := by
      rw [hle, hc' i, Scheme.le_iff_specializes]
      exact (specializes_iff_mem_closure).2 hi
    have h2 : c' i ≤ x := hmx h1
    have h3 := (hle _ _).1 h2
    have h4 := (hle _ _).1 h1
    apply hinj
    rw [hc' i] at h3 h4 ⊢
    exact (Specializes.antisymm (show _ ⤳ _ from h3) (show _ ⤳ _ from h4)).eq
  refine ⟨I, c', Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal Z, ?_, hsupp, hc', ?_, hmax⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := hmax x hx
    rw [hH, hc' i, hc i]
  · intro i
    refine Order.coheight_eq_zero.2 fun z hz => ?_
    have hjz : I.subschemeι z ∈ Set.range I.subschemeι := ⟨z, rfl⟩
    rw [hrange] at hjz
    obtain ⟨i', hi'⟩ := Set.mem_iUnion.1 hjz
    have hz1 : c i ≤ I.subschemeι z := hc' i ▸ (hle _ _).1 hz
    have hz2 : I.subschemeι z ≤ c i' := by
      rw [Scheme.le_iff_specializes]; exact (specializes_iff_mem_closure).2 hi'
    rw [hle, hc' i]
    by_cases h : c i' ≤ c i
    · exact hz2.trans h
    · exfalso
      have hlt : c i < c i' := lt_of_le_not_ge (hz1.trans hz2) h
      have hfin : Order.height (c i) < ⊤ := by rw [hc i]; simp
      have := Order.height_strictMono hlt hfin
      rw [hc i, hc i'] at this
      exact lt_irrefl _ this


section Iso

theorem exists_powIso {C : Scheme.{u}} (j : C ⟶ X) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 ((Scheme.Modules.pullback j).obj L)]
    (m : ℕ) :
    Nonempty (Stacks.Ample.tensorPowModule C ((Scheme.Modules.pullback j).obj L) m ≅
      (Scheme.Modules.pullback j).obj (Nt L m)) := by
  have e1 := Stacks.PowerFamilyBridge.tensorPowerModuleIso C ((Scheme.Modules.pullback j).obj L) m
  have e2 := Stacks.Algebraization.pullbackTensorPowSchemeIso j L m
  exact ⟨e1.symm ≪≫ e2.symm⟩

/-- The `Γ(Y, U)`-linear map induced by a morphism of modules on sections over `U`. -/
def appLinear {Y : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N) (U : Y.Opens) : Γ(M, U) →ₗ[Γ(Y, U)] Γ(N, U) where
  toFun x := φ.app U x
  map_add' x y := map_add (φ.app U).hom x y
  map_smul' r x := Scheme.Modules.Hom.app_smul φ r x

theorem app_res {Y : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N) (U : Y.Opens) (x : Γ(M, ⊤)) :
    φ.app U (M.presheaf.map (homOfLE le_top).op x) =
      N.presheaf.map (homOfLE le_top).op (φ.app ⊤ x) := by
  have := φ.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op
  exact congr($(this) x)

theorem app_inv_app {Y : Scheme.{u}} {M N : Y.Modules} (θ : M ≅ N) (U : Y.Opens) (y : Γ(M, U)) :
    θ.inv.app U (θ.hom.app U y) = y := by
  have := congr(Scheme.Modules.Hom.app $(θ.hom_inv_id) U)
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at this
  exact congr($(this) y)

theorem app_app_inv {Y : Scheme.{u}} {M N : Y.Modules} (θ : M ≅ N) (U : Y.Opens) (y : Γ(N, U)) :
    θ.hom.app U (θ.inv.app U y) = y := by
  have := congr(Scheme.Modules.Hom.app $(θ.inv_hom_id) U)
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at this
  exact congr($(this) y)

theorem zeroSchemeOfSection_iso {Y : Scheme.{u}} {M N : Y.Modules} (θ : M ≅ N) (s : Γ(M, ⊤)) :
    Stacks.Chow.zeroSchemeOfSection Y N (θ.hom.app ⊤ s) =
      Stacks.Chow.zeroSchemeOfSection Y M s := by
  unfold Stacks.Chow.zeroSchemeOfSection
  congr 1
  funext U
  congr 1
  ext a
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.comp (appLinear θ.hom U.1), ?_⟩
    show _ = φ (θ.hom.app U.1 _)
    rw [app_res]
  · rintro ⟨ψ, rfl⟩
    refine ⟨ψ.comp (appLinear θ.inv U.1), ?_⟩
    show _ = ψ (θ.inv.app U.1 (N.presheaf.map (homOfLE le_top).op (θ.hom.app ⊤ s)))
    rw [← app_res, app_inv_app]

end Iso

/-- **(F3)** `(j^*L)^{⊗ m}` (the `Stacks.Ample` tensor power used by `exists_sections_curve`) versus
`j^*(L^{⊗ m})`: a bijection on global sections preserving zero schemes. -/
theorem exists_sectionEquiv {C : Scheme.{u}} (j : C ⟶ X) [IsClosedImmersion j]
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 ((Scheme.Modules.pullback j).obj L)]
    (m : ℕ) :
    ∃ φ : Γ(Stacks.Ample.tensorPowModule C ((Scheme.Modules.pullback j).obj L) m, ⊤) →
        Γ((Scheme.Modules.pullback j).obj (Nt L m), ⊤),
      Function.Surjective φ ∧ ∀ s,
        Stacks.Chow.zeroSchemeOfSection C (Stacks.Ample.tensorPowModule C
          ((Scheme.Modules.pullback j).obj L) m) s =
        Stacks.Chow.zeroSchemeOfSection C ((Scheme.Modules.pullback j).obj (Nt L m)) (φ s) := by
  obtain ⟨e⟩ := exists_powIso j L m
  exact ⟨fun s => e.hom.app ⊤ s, fun y => ⟨e.inv.app ⊤ y, app_app_inv e ⊤ y⟩,
    fun s => (zeroSchemeOfSection_iso e s).symm⟩

/-- **(F4)** The zero scheme of the restriction of a section is the pullback of its zero scheme
(`Stacks.Divisors.zeroScheme_pullback`, translated to `zeroSchemeOfSection`). -/
theorem zeroScheme_resSec {C : Scheme.{u}} (j : C ⟶ X) [IsClosedImmersion j]
    (E : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 E]
    (t : Γ(E, ⊤)) :
    Stacks.Chow.zeroSchemeOfSection C ((Scheme.Modules.pullback j).obj E) (resSec j E t) =
      (Stacks.Chow.zeroSchemeOfSection X E t).comap j :=
  by
  have h := Stacks.Divisors.zeroScheme_pullback j E t
  have e : resSec j E t = pullbackGlobalSections j E t := by
    rw [← Stacks.AlgebraicGeometry.ChartBaseChange.pullbackSection_top_eq_pullbackGlobalSections j
      E le_top t]
    unfold Scheme.Modules.pullbackSection resSec
      Stacks.AlgebraicGeometry.PullbackUnit.pullbackSection
    change _ = ConcreteCategory.hom (((Scheme.Modules.pullback j).obj E).val.map (𝟙 _)) _
    simp
    rfl
  rw [e]; exact h

/-- **(F5)** Serre surjectivity (`KLOS.Serre.exists_surjective_resSec`) plus avoidance: for `m ≫ 0`
every section of `j^*(L^m)` lifts to a section of `L^m` which, in addition, is nonvanishing at
the finitely many points of `Sg` off `C`. -/
theorem exists_lift_avoiding (f : X ⟶ Spec (.of k)) [IsProper f] (hk : CharZero k) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hLa : Scheme.Modules.IsAmple X L) (I : X.IdealSheafData) [IsReduced I.subscheme]
    (Sg : Set X) (hSg : Sg.Finite) :
    ∃ M₁ : ℕ, ∀ m : ℕ, M₁ ≤ m → ∀ u : Γ((Scheme.Modules.pullback I.subschemeι).obj (Nt L m), ⊤),
      ∃ t : Γ(Nt L m, ⊤), resSec I.subschemeι (Nt L m) t = u ∧
        ∀ x ∈ Sg, x ∉ Set.range I.subschemeι → x ∉ zl L m t := by
  obtain ⟨M₀, hM₀⟩ := KLOS.Serre.exists_surjective_resSec f L hLa I
  obtain ⟨M₂, hM₂⟩ := exists_avoid f hk L hLa I Sg hSg
  refine ⟨max M₀ M₂, fun m hm u => ?_⟩
  obtain ⟨t, ht⟩ := hM₀ m (le_trans (le_max_left _ _) hm) u
  obtain ⟨t', ht', hav⟩ := hM₂ m (le_trans (le_max_right _ _) hm) t
  exact ⟨t', ht'.trans ht, hav⟩

/-- The kernel of `C_x ↪ C ↪ X` is the integral closed subscheme of `X` at `j x`. -/
theorem ker_integralComponent (I : X.IdealSheafData) (x : I.subscheme) :
    ((Stacks.Chow.integralComponentAt x).subschemeι ≫ I.subschemeι).ker =
      Stacks.Chow.integralComponentAt (I.subschemeι x) := by
  set Vc := Stacks.Chow.integralComponentAt x with hVc
  haveI : IsReduced Vc.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  set m := Vc.subschemeι ≫ I.subschemeι with hm
  have hemb : Topology.IsClosedEmbedding I.subschemeι := IsClosedImmersion.isClosedEmbedding _
  have hrange : Set.range m = closure {I.subschemeι x} := by
    rw [hm, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.IdealSheafData.range_subschemeι,
      Stacks.Chow.coe_support_integralComponentAt, ← hemb.closure_image_eq, Set.image_singleton]
  have hsupp : m.ker.support = TopologicalSpace.Closeds.closure ({I.subschemeι x} : Set X) := by
    apply TopologicalSpace.Closeds.ext
    rw [Scheme.Hom.support_ker, hrange, closure_closure]
    rfl
  rw [Stacks.Chow.ker_eq_vanishingIdeal_support_of_isReduced m, hsupp]
  rfl

/-- The integral closed subscheme of `C` at `x` is the integral closed subscheme of `X` at `j x`. -/
theorem integralComponent_iso (I : X.IdealSheafData) (x : I.subscheme) :
    ∃ e : (Stacks.Chow.integralComponentAt x).subscheme ≅
        (Stacks.Chow.integralComponentAt (I.subschemeι x)).subscheme,
      e.hom ≫ (Stacks.Chow.integralComponentAt (I.subschemeι x)).subschemeι =
        (Stacks.Chow.integralComponentAt x).subschemeι ≫ I.subschemeι := by
  have hker := ker_integralComponent I x
  set m := (Stacks.Chow.integralComponentAt x).subschemeι ≫ I.subschemeι with hm
  suffices H : ∀ V : X.IdealSheafData, m.ker = V →
      ∃ e : (Stacks.Chow.integralComponentAt x).subscheme ≅ V.subscheme, e.hom ≫ V.subschemeι = m
        from H _ hker
  intro V hV
  subst hV
  exact ⟨asIso m.toImage, m.toImage_imageι⟩

/-- The integral closed subscheme at a point of height one has dimension `≤ 1`. -/
theorem dim_integralComponent_le {Y : Scheme.{u}} {c : Y} (hc : height c = 1) :
    topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme ≤ 1 := by
  have h := topologicalKrullDim_closure_singleton_eq_height c
  have h2 := Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_range_eq
    (Stacks.Chow.integralComponentAt c).subschemeι
  rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt, h,
    hc] at h2
  exact h2.symm.le.trans (by simp)

/-- For a point of height one, `cycleDegree` is the degree of the pullback to the integral
closed subscheme (extracted from `cycleDegree_formula`). -/
theorem cycleDegree_eq_curveDegree {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of k)) [IsProper g] (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] {c : Y} (hc : height c = 1)
    (hdimC : topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme ≤ 1) :
    haveI : IsProper ((Stacks.Chow.integralComponentAt c).subschemeι ≫ g) := inferInstance
    haveI : SheafOfModules.IsInvertible (Stacks.Chow.integralComponentAt c).subscheme.presheaf
        (Stacks.Chow.integralComponentAt c).subscheme.ringCatSheaf.2
        ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt c).subschemeι).obj L) :=
      Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback _ L
    cycleDegree k g L c = invertibleCurveDegree k
      ((Stacks.Chow.integralComponentAt c).subschemeι ≫ g) hdimC
      ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt c).subschemeι).obj L) := by
  haveI : IsProper ((Stacks.Chow.integralComponentAt c).subschemeι ≫ g) := inferInstance
  haveI hLc : SheafOfModules.IsInvertible (Stacks.Chow.integralComponentAt c).subscheme.presheaf
      (Stacks.Chow.integralComponentAt c).subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt c).subschemeι).obj L) :=
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback _ L
  have hd : (height c).toNat = 1 := by rw [hc]; rfl
  have key : ∀ (d : ℕ) (h : topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme ≤ d)
      (hd : d = 1), intersectionNumber k g (Stacks.Chow.integralComponentAt c).subschemeι d h
        (fun _ => L) = invertibleCurveDegree k
          ((Stacks.Chow.integralComponentAt c).subschemeι ≫ g) hdimC
          ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt c).subschemeι).obj L) := by
    rintro d h rfl
    exact intersectionNumber_one_eq_invertibleCurveDegree k g _ hdimC L
  unfold cycleDegree
  rw [dif_pos (hd ▸ hdimC)]
  exact key _ _ hd

/-- **(F2)** Degrees on `C` and on `X` agree: `deg_{C_x}(j^*L) = deg_{closure{j x}} L`. -/
theorem cycleDegree_pullback (I : X.IdealSheafData) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible I.subscheme.presheaf I.subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback I.subschemeι).obj L)]
    (x : I.subscheme) (hx : height (I.subschemeι x) = 1) :
    cycleDegree k (I.subschemeι ≫ f) ((Scheme.Modules.pullback I.subschemeι).obj L) x =
      cycleDegree k f L (I.subschemeι x) := by
  have hxC : height x = 1 := (height_eq_closedImmersion I.subschemeι x).trans hx
  have dimV := dim_integralComponent_le hx
  have dimVc := dim_integralComponent_le hxC
  rw [cycleDegree_eq_curveDegree (I.subschemeι ≫ f) _ hxC dimVc, cycleDegree_eq_curveDegree f L hx dimV]
  have key := invertibleCurveDegree_pullback_subschemeι_eq_of_ker_eq k f
    ((Stacks.Chow.integralComponentAt x).subschemeι ≫ I.subschemeι)
    (Stacks.Chow.integralComponentAt (I.subschemeι x)) (ker_integralComponent I x) dimV
    dimVc L
  rw [key]
  exact invertibleCurveDegree_congr k (Category.assoc _ _ _).symm dimVc
    ((Scheme.Modules.pullbackComp (Stacks.Chow.integralComponentAt x).subschemeι
      I.subschemeι).app L)

/-- **(F6)** Reducedness of `C_x ∩ Z|_C` is the same as reducedness of `closure{j x} ∩ Z`
(for `C = I.subscheme` reduced: `comap j (integralComponentAt (j x)) = integralComponentAt x`
and the pullback squares paste). -/
theorem isReduced_pullback_comap_iff (I : X.IdealSheafData) [IsReduced I.subscheme]
    (Z : X.IdealSheafData) (x : I.subscheme) :
    IsReduced (Limits.pullback (Stacks.Chow.integralComponentAt x).subschemeι
      (Z.comap I.subschemeι).subschemeι) ↔
    IsReduced (Limits.pullback (Stacks.Chow.integralComponentAt (I.subschemeι x)).subschemeι
      Z.subschemeι) := by
  obtain ⟨e, he⟩ := integralComponent_iso I x
  have h1 : (Z.comap I.subschemeι).comap (Stacks.Chow.integralComponentAt x).subschemeι =
      (Z.comap (Stacks.Chow.integralComponentAt (I.subschemeι x)).subschemeι).comap e.hom := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, he]
  let iso : Limits.pullback (Stacks.Chow.integralComponentAt x).subschemeι
      (Z.comap I.subschemeι).subschemeι ≅
      Limits.pullback (Stacks.Chow.integralComponentAt (I.subschemeι x)).subschemeι
        Z.subschemeι :=
    ((Z.comap I.subschemeι).comapIso (Stacks.Chow.integralComponentAt x).subschemeι).symm ≪≫
      eqToIso (congrArg Scheme.IdealSheafData.subscheme h1) ≪≫
      ((Z.comap (Stacks.Chow.integralComponentAt (I.subschemeι x)).subschemeι).comapIso e.hom) ≪≫
      asIso (Limits.pullback.snd e.hom
        (Z.comap (Stacks.Chow.integralComponentAt (I.subschemeι x)).subschemeι).subschemeι) ≪≫
      (Z.comapIso (Stacks.Chow.integralComponentAt (I.subschemeι x)).subschemeι)
  exact ⟨fun h => isReduced_of_isOpenImmersion iso.inv, fun h => isReduced_of_isOpenImmersion iso.hom⟩

/-- **(F7)** A closed immersion induces isomorphisms of residue fields (over `k`). -/
theorem residueField_iso (I : X.IdealSheafData) (x : I.subscheme) :
    letI := residueAlgebra (I.subschemeι ≫ f) x
    letI := residueAlgebra f (I.subschemeι x)
    Nonempty (I.subscheme.residueField x ≃ₐ[k] X.residueField (I.subschemeι x)) := by
  letI := residueAlgebra (I.subschemeι ≫ f) x
  letI := residueAlgebra f (I.subschemeι x)
  haveI := residueFieldMap_isIso_of_isClosedImmersion I.subschemeι x
  refine ⟨AlgEquiv.ofRingEquiv
    (f := (asIso (I.subschemeι.residueFieldMap x)).commRingCatIsoToRingEquiv.symm) fun r => ?_⟩
  rw [RingEquiv.symm_apply_eq]
  have h1 : algebraMap k (X.residueField (I.subschemeι x)) r =
      X.Γevaluation (I.subschemeι x) (f.appTop ((Scheme.ΓSpecIso (.of k)).inv r)) := rfl
  have h2 : algebraMap k (I.subscheme.residueField x) r =
      I.subscheme.Γevaluation x ((I.subschemeι ≫ f).appTop ((Scheme.ΓSpecIso (.of k)).inv r)) :=
    rfl
  rw [h2]
  show _ = I.subschemeι.residueFieldMap x (algebraMap k (X.residueField (I.subschemeι x)) r)
  rw [h1, Scheme.Γevaluation_naturality_apply]
  rfl

/-- **(F8)** A point of height `1` in a surface (`dim X = 2`) is not in a closed subset all of whose
points have coheight `≥ 2`. -/
theorem not_mem_codimTwo (hdim : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) {S : Set X}
    (hS : IsCodimTwo S) {c : X} (hc : height c = 1) : c ∉ S := by
  intro hcS
  have h2 := hS.2 c hcS
  have hsum := Order.height_add_coheight_le_krullDim c
  rw [Stacks.AlgebraicGeometry.AmpleDimensionOne.krullDim_eq_topologicalKrullDim X, hdim, hc] at hsum
  have h3 : ((1 + 2 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞) :=
    le_trans (by exact_mod_cast add_le_add_right h2 1) hsum
  norm_num at h3

/-- **(F9)** A closed set missing the generic point `c` of a curve meets `closure{c}` in a finite
set (a noetherian space; the points of `closure{c} ∖ {c}` have height `0`, so are closed). -/
theorem finite_inter_closure [TopologicalSpace.NoetherianSpace X] {D : Set X} (hD : IsClosed D) {c : X}
    (hc : height c = 1) (hcD : c ∉ D) : (D ∩ closure {c}).Finite := by
  obtain ⟨T, hTfin, hTcl, hTirr, hTeq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
      (hD.inter isClosed_closure)
  rw [hTeq]
  refine hTfin.sUnion fun t ht => ?_
  have hsub : t ⊆ D ∩ closure {c} := hTeq ▸ Set.subset_sUnion_of_mem ht
  obtain ⟨w, hw⟩ := QuasiSober.sober (hTirr t ht) (hTcl t ht)
  have hwt : w ∈ t := hw.mem
  have hwD := (hsub hwt).1
  have hwc : w ≤ c := by
    have := (hsub hwt).2
    rwa [← specializes_iff_mem_closure] at this
  have hne : w ≠ c := fun h => hcD (h ▸ hwD)
  have hlt : w < c := lt_of_le_not_ge hwc fun h =>
    hne (Specializes.antisymm (show c ⤳ w from hwc) (show w ⤳ c from h)).symm.eq
  have hmin : IsMin w := by
    by_contra hnm
    obtain ⟨y, hy⟩ := not_isMin_iff.1 hnm
    have hle : Order.height w ≤ 1 := hc ▸ Order.height_mono hlt.le
    have hlt1 : Order.height w < ⊤ := lt_of_le_of_lt hle (by simp)
    have hlty : Order.height y < ⊤ := lt_of_le_of_lt (Order.height_mono hy.le) hlt1
    have h1 := Order.height_strictMono hy hlty
    have h2 := Order.height_strictMono hlt hlt1
    rw [hc] at h2
    have h3 : Order.height w = 0 := ENat.lt_one_iff_eq_zero.1 h2
    rw [h3] at h1
    exact not_lt_zero' h1
  have hcl : IsClosed ({w} : Set X) := (isMin_iff_isClosed_singleton w).1 hmin
  have : t = {w} := by rw [← hw.def, hcl.closure_eq]
  rw [this]; exact Set.finite_singleton w

/-- **(F10)** The degree of a curve with respect to an ample sheaf is positive (Stacks 0BEV). -/
theorem cycleDegree_pos (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hLa : Scheme.Modules.IsAmple X L) {c : X} (hc : height c = 1) : 0 < cycleDegree k f L c := by
  have hdimC : topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme =
      ((1 : ℕ) : WithBot ℕ∞) := by
    have h := topologicalKrullDim_closure_singleton_eq_height c
    have h2 := Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_range_eq
      (Stacks.Chow.integralComponentAt c).subschemeι
    rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt, h,
      hc] at h2
    exact h2.symm.trans (by simp)
  have hd : (height c).toNat = 1 := by rw [hc]; rfl
  have key : ∀ (d : ℕ) (h : topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme =
      (d : WithBot ℕ∞)), 0 < intersectionNumber k f (Stacks.Chow.integralComponentAt c).subschemeι
        d h.le (fun _ => L) := fun d h =>
    intersectionNumber_pos k f _ d h _ (fun _ => hLa)
  unfold cycleDegree
  have hle : topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme ≤
      ((height c).toNat : WithBot ℕ∞) := by rw [hd]; exact hdimC.le
  rw [dif_pos hle]
  have key2 : ∀ d : ℕ, d = 1 → ∀ h : topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme ≤
      (d : WithBot ℕ∞), 0 < intersectionNumber k f (Stacks.Chow.integralComponentAt c).subschemeι
        d h (fun _ => L) := by
    rintro d rfl h
    exact key 1 hdimC
  exact key2 _ hd _

/-- **(F11)** For a closed immersion, the preimage of `closure{j x}` is `closure{x}`. -/
theorem preimage_closure {C : Scheme.{u}} (j : C ⟶ X) [IsClosedImmersion j] (x : C) :
    j ⁻¹' closure {j x} = closure {x} := by
  rw [j.isEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]


/-- **(F12)** The pullback of an ample sheaf along a closed immersion is ample. -/
theorem isAmple_pullback {C : Scheme.{u}} (j : C ⟶ X) [IsClosedImmersion j]
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hLa : Scheme.Modules.IsAmple X L) :
    Scheme.Modules.IsAmple C ((Scheme.Modules.pullback j).obj L) :=
  (Stacks.AmpleBridge.isAmple_iff_isAmple C _).1
    (Stacks.AmplePullback.isAmple_modulePullback_of_isClosedImmersion j L
      ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hLa))

end KLOS.GProofs

end
