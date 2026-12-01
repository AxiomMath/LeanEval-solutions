module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxV
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Factorization
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer
public import StacksFrontier.AlgebraicGeometry.Cube.SectionNeighbourhood

set_option maxSynthPendingDepth 3

/-!
# Local charts of the graph closure `Γ`

Over a trivializing affine open `U ⊆ S` of `L`, the part of `Γ` above `U` is isomorphic to
`Spec (Γ(U)[X] / (a₀ + a₁ X))`, where `a_i ∈ Γ(U)` represents `s_i|_U`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Polynomial TopologicalSpace

universe u

namespace KLOS.Lsim

section Frame

variable (X : Scheme.{u}) (L : X.Modules)
  [h : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

/-- Trivializing affine opens of an invertible module are cofinal. -/
theorem exists_affine_frame_subset (x : X) (V : X.Opens) (hx : x ∈ V) :
    ∃ (U : X.affineOpens)
      (_eU : L.over U.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over U.1)),
      x ∈ U.1 ∧ U.1 ≤ V := by
  classical
  have hfree :=
    (Stacks.SheafOfModules.isInvertible_iff_isFiniteLocallyFreeOfRank_one_algebraicGeometry
      (X := X.toRingedSpace) L).mp h
  obtain ⟨q, hq, hrank⟩ := hfree.exists_isFiniteLocallyFreeOfRankData
  have hxcover : x ∈ ⨆ i, q.X i := by
    rw [(Opens.coversTop_iff X q.X).mp q.coversTop]
    simp
  rw [TopologicalSpace.Opens.mem_iSup] at hxcover
  obtain ⟨i, hxi⟩ := hxcover
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWmeet⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (⟨hx, hxi⟩ : x ∈ V ⊓ q.X i)
      (V ⊓ q.X i).isOpen
  let U : X.affineOpens := ⟨W, hW⟩
  have hWsubset : (U : X.Opens) ≤ V ⊓ q.X i := fun _ hy => hWmeet hy
  have : IsIso (q.generators i).π := hq.isIso i
  let eIndex : (q.generators i).I ≃ PUnit.{u + 1} :=
    (hrank i).some.trans (Equiv.equivPUnit _)
  let eV : L.over (q.X i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (q.X i)) :=
    (asIso (q.generators i).π).symm ≪≫
      (SheafOfModules.freeFunctor (R := X.ringCatSheaf.over (q.X i))).mapIso eIndex.toIso ≪≫
      Limits.coproductUniqueIso
        (fun _ : PUnit.{u + 1} => SheafOfModules.unit (X.ringCatSheaf.over (q.X i)))
  let g : (U : X.Opens) ⟶ q.X i := homOfLE (hWsubset.trans inf_le_right)
  exact ⟨U, ((SheafOfModules.overFunctorMap X.ringCatSheaf g).app L).symm ≪≫
      (SheafOfModules.overMap X.ringCatSheaf g).mapIso eV ≪≫
      SheafOfModules.overMapUnitIso g, hxW, hWsubset.trans inf_le_left⟩

/-- A trivialization of a sheaf of modules over an open, transported to the open subscheme. -/
def frameIsoOnOpen {U : X.affineOpens}
    (eU : L.over U.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over U.1)) :
    L.restrict U.1.ι ≅ SheafOfModules.unit ((U.1).toScheme.ringCatSheaf) :=
  let α := Scheme.Modules.overFunctorEquiv (X := X) U.1
  (α.app L).symm ≪≫ (Scheme.Modules.overEquiv U.1).functor.mapIso eU ≪≫
    (α.app (SheafOfModules.unit X.ringCatSheaf) ≪≫ Scheme.Modules.restrictUnitIso U.1.ι)

end Frame

section LemmaG

/-- The structure sheaf as a module over itself, ascribed at the `Scheme.Modules` spelling. -/
abbrev unitMod (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- The unit section of the structure sheaf vanishes nowhere. -/
theorem nonvanishingLocus_unit_eq_basicOpen' {Y : Scheme.{u}}
    (r : Γ(SheafOfModules.unit Y.ringCatSheaf, (⊤ : Y.Opens))) :
    Stacks.Ample.nonvanishingLocus (SheafOfModules.unit Y.ringCatSheaf) r
      = (Y.basicOpen (U := ⊤) r : Set Y) :=
  (Stacks.AmpleBridge.nonvanishingLocus_sectionsOfTop _ r).symm.trans
    ((Stacks.SheafOfModules.nonvanishingLocus_unit_eq_basicOpen Y.toRingedSpace
      (Stacks.SheafOfModules.sectionsOfTop _ r)).trans
      (congrArg (fun z => (Y.basicOpen (U := ⊤) z : Set Y))
        (Stacks.SheafOfModules.sectionsOfTop_eval_top _ r)))

/-- For a globally trivialized invertible module `M ≅ 𝒪`, linear combinations of pulled-back
sections are zero iff the corresponding combination of pulled-back functions is. -/
theorem pullback_comb_eq_zero_iff {X Z : Scheme.{u}} (h : Z ⟶ X) (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (e : M ≅ unitMod X) (m₀ m₁ : Γ(M, ⊤)) (t : Γ(Z, ⊤)) :
    pullbackGlobalSections h M m₀ + t • pullbackGlobalSections h M m₁ = 0 ↔
      h.appTop (e.hom.app ⊤ m₀) + t * h.appTop (e.hom.app ⊤ m₁) = 0 := by
  have hiso : IsIso (e.hom.app ⊤) := Scheme.Modules.Hom.isIso_iff_isIso_app.mp e.isIso_hom ⊤
  let one : Γ(unitMod X, ⊤) := (1 : Γ(X, ⊤))
  let w : Γ(M, ⊤) := e.inv.app ⊤ one
  have hw : e.hom.app ⊤ w = one := by
    have := congrArg (fun φ => φ.app ⊤ one) e.inv_hom_id
    exact this
  have hsm : ∀ c : Γ(X, ⊤), e.hom.app ⊤ (c • w) = c := fun c => by
    have h1 := Scheme.Modules.Hom.app_smul e.hom (U := ⊤) c w
    exact h1.trans ((congrArg (fun y => c • y) hw).trans (mul_one c))
  let cf : Γ(M, ⊤) → Γ(X, ⊤) := fun m => e.hom.app ⊤ m
  have hm : ∀ m : Γ(M, ⊤), m = cf m • w := fun m =>
    (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).injective (hsm (cf m)).symm
  have hh : ∀ z, h.base z ∉ zeroSetOf M w := by
    intro z hz
    apply hz
    have h1 := AlgebraicGeometry.Cube.nonvanishingLocus_hom_app_top_of_iso e w
    have hw' : e.hom.val.app (op ⊤) w = one := hw
    rw [hw', nonvanishingLocus_unit_eq_basicOpen' one] at h1
    have h3 : (X.basicOpen (U := ⊤) one : Set X) = Set.univ := by
      have : X.basicOpen (U := ⊤) one = ⊤ := X.basicOpen_of_isUnit (isUnit_one (M := Γ(X, ⊤)))
      rw [this]; rfl
    rw [h3] at h1
    exact h1 ▸ Set.mem_univ _
  have hbij := bijective_smul_pullbackGlobalSections (L := M) h w hh
  have hsum : pullbackGlobalSections h M m₀ + t • pullbackGlobalSections h M m₁ =
      (h.appTop (cf m₀) + t * h.appTop (cf m₁)) • pullbackGlobalSections h M w := by
    conv_lhs => rw [hm m₀, hm m₁]
    rw [AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul,
      AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul, smul_smul, add_smul]
  rw [hsum]
  constructor
  · intro h0
    exact hbij.injective ((h0.trans (zero_smul _ _).symm))
  · intro h0
    rw [show h.appTop (cf m₀) + t * h.appTop (cf m₁) = 0 from h0, zero_smul]

end LemmaG

section LemmaR

theorem moduleHom_app_smul' {X : Scheme.{u}} {F G : X.Modules}
    (b : F ⟶ G) (r : Γ(X, ⊤)) (s : Γ(F, ⊤)) :
    b.app ⊤ (r • s) = r • b.app ⊤ s :=
  (b.val.app (op ⊤)).hom.map_smul r s

open AlgebraicGeometry.SectionsEqualizer in
/-- Vanishing of a linear combination of pulled-back sections along a composite. -/
theorem comb_comp_eq_zero_iff {Z Y S : Scheme.{u}} (h' : Z ⟶ Y) (ι : Y ⟶ S) (L : S.Modules)
    (s₀ s₁ : Γ(L, ⊤)) (t : Γ(Z, ⊤)) :
    pullbackGlobalSections (h' ≫ ι) L s₀ + t • pullbackGlobalSections (h' ≫ ι) L s₁ = 0 ↔
      pullbackGlobalSections h' ((Scheme.Modules.pullback ι).obj L) (pullbackGlobalSections ι L s₀) +
        t • pullbackGlobalSections h' ((Scheme.Modules.pullback ι).obj L)
          (pullbackGlobalSections ι L s₁) = 0 := by
  rw [← pullbackGlobalSections_comp h' ι L s₀, ← pullbackGlobalSections_comp h' ι L s₁,
    ← moduleHom_app_smul', ← map_add]
  exact Stacks.Divisors.hom_app_eq_zero_iff_of_isIso
    ((Scheme.Modules.pullbackComp h' ι).hom.app L) ⊤ _

end LemmaR

section HomOfRing

/-- A morphism `Z ⟶ Y` into an affine scheme from a ring map on global sections. -/
def homOfRing {Z Y : Scheme.{u}} [IsAffine Y] (φ : Γ(Y, ⊤) ⟶ Γ(Z, ⊤)) : Z ⟶ Y :=
  Z.toSpecΓ ≫ Spec.map φ ≫ Y.isoSpec.inv

theorem isoSpec_inv_appTop' (Y : Scheme.{u}) [IsAffine Y] :
    Y.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv := by
  rw [← cancel_mono (Scheme.ΓSpecIso Γ(Y, ⊤)).hom, Iso.inv_hom_id]
  have h1 : Y.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).hom := by
    show Y.toSpecΓ.appTop = _
    exact Scheme.toSpecΓ_appTop Y
  rw [← h1, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
  simp

theorem homOfRing_appTop {Z Y : Scheme.{u}} [IsAffine Y] (φ : Γ(Y, ⊤) ⟶ Γ(Z, ⊤)) :
    (homOfRing φ).appTop = φ := by
  unfold homOfRing
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, isoSpec_inv_appTop', Scheme.toSpecΓ_appTop,
    ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem hom_ext_affine {Z Y : Scheme.{u}} [IsAffine Y] {f g : Z ⟶ Y}
    (h : f.appTop = g.appTop) : f = g := ext_of_isAffine h

end HomOfRing

section PolyQuot

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The quotient `A[X] / (a₀ + a₁ X)`. -/
abbrev PencilRing (a₀ a₁ : A) : Type _ := A[X] ⧸ Ideal.span {(C a₀ + Polynomial.X * C a₁ : A[X])}

/-- The structure map `A → A[X] / (a₀ + a₁ X)`. -/
def pencilC (a₀ a₁ : A) : A →+* PencilRing a₀ a₁ :=
  (Ideal.Quotient.mk _).comp Polynomial.C

/-- The class of `X` in `A[X] / (a₀ + a₁ X)`. -/
def pencilX (a₀ a₁ : A) : PencilRing a₀ a₁ := Ideal.Quotient.mk _ Polynomial.X

theorem pencil_rel (a₀ a₁ : A) : pencilC a₀ a₁ a₀ + pencilX a₀ a₁ * pencilC a₀ a₁ a₁ = 0 := by
  have : Ideal.Quotient.mk (Ideal.span {(C a₀ + Polynomial.X * C a₁ : A[X])})
      (C a₀ + Polynomial.X * C a₁) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  simp only [map_add, map_mul] at this
  simpa [pencilC, pencilX] using this

/-- Maps out of `A[X] / (a₀ + a₁ X)`. -/
def pencilLift (a₀ a₁ : A) (ρ : A →+* B) (b : B) (h : ρ a₀ + b * ρ a₁ = 0) :
    PencilRing a₀ a₁ →+* B :=
  Ideal.Quotient.lift _ (Polynomial.eval₂RingHom ρ b) (by
    intro g hg
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hg
    have : ρ a₀ + ρ a₁ * b = 0 := by rw [mul_comm]; exact h
    simp [this])

theorem pencilLift_C (a₀ a₁ : A) (ρ : A →+* B) (b : B) (h : ρ a₀ + b * ρ a₁ = 0) (a : A) :
    pencilLift a₀ a₁ ρ b h (pencilC a₀ a₁ a) = ρ a := by
  simp [pencilLift, pencilC]

theorem pencilLift_X (a₀ a₁ : A) (ρ : A →+* B) (b : B) (h : ρ a₀ + b * ρ a₁ = 0) :
    pencilLift a₀ a₁ ρ b h (pencilX a₀ a₁) = b := by
  simp [pencilLift, pencilX]

theorem pencil_hom_ext (a₀ a₁ : A) {f g : PencilRing a₀ a₁ →+* B}
    (hC : ∀ a, f (pencilC a₀ a₁ a) = g (pencilC a₀ a₁ a)) (hX : f (pencilX a₀ a₁) = g (pencilX a₀ a₁)) :
    f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a; exact hC a
  · exact hX

end PolyQuot

section Chart

variable {S : Scheme.{u}} {L : S.Modules}
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] {s₀ s₁ : Γ(L, ⊤)}
  (U : S.Opens) (e : (Scheme.Modules.pullback U.ι).obj L ≅ unitMod U.toScheme)

/-- The function on `U` representing the restriction of `s` in the trivialization `e`. -/
def chartFun (s : Γ(L, ⊤)) : Γ(U.toScheme, ⊤) := e.hom.app ⊤ (pullbackGlobalSections U.ι L s)

omit [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] in
theorem chart_criterion [SheafOfModules.IsInvertible U.toScheme.presheaf U.toScheme.ringCatSheaf.2
      ((Scheme.Modules.pullback U.ι).obj L)]
    {Z : Scheme.{u}} (h' : Z ⟶ U.toScheme) (t : Γ(Z, ⊤)) :
    pullbackGlobalSections (h' ≫ U.ι) L s₀ + t • pullbackGlobalSections (h' ≫ U.ι) L s₁ = 0 ↔
      h'.appTop (chartFun U e s₀) + t * h'.appTop (chartFun U e s₁) = 0 :=
  (comb_comp_eq_zero_iff h' U.ι L s₀ s₁ t).trans
    (pullback_comb_eq_zero_iff h' _ e _ _ t)

end Chart

section ChartIso

variable {S : Scheme.{u}} {L : S.Modules}
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] {s₀ s₁ : Γ(L, ⊤)}
  (U : S.Opens) [IsAffine U.toScheme]
  (e : (Scheme.Modules.pullback U.ι).obj L ≅ unitMod U.toScheme)
  [SheafOfModules.IsInvertible U.toScheme.presheaf U.toScheme.ringCatSheaf.2
      ((Scheme.Modules.pullback U.ι).obj L)]

/-- **The chart.**  Over an affine open `U` on which `L` is trivialized by `e`, the part of the
graph closure above `U` is `Spec (Γ(U)[X] / (a₀ + a₁ X))`. -/
theorem chart_iso :
    Nonempty ((graphToS L s₀ s₁ ⁻¹ᵁ U).toScheme ≅
      Spec (CommRingCat.of (PencilRing (chartFun U e s₀) (chartFun U e s₁)))) := by
  set a₀ := chartFun U e s₀ with ha₀
  set a₁ := chartFun U e s₁ with ha₁
  set To : (graphZ L s₀ s₁).Opens := graphToS L s₀ s₁ ⁻¹ᵁ U with hTo
  set Rg := CommRingCat.of (PencilRing a₀ a₁) with hRg
  -- the projection of `T` to `U`
  have hTU : ∀ t : To.toScheme, (To.ι ≫ graphToS L s₀ s₁).base t ∈ U := fun t => t.2
  let gT : To.toScheme ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι (To.ι ≫ graphToS L s₀ s₁) (by
      rintro _ ⟨t, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hTU t)
  have hgT : gT ≫ U.ι = To.ι ≫ graphToS L s₀ s₁ := IsOpenImmersion.lift_fac _ _ _
  let tT : Γ(To.toScheme, ⊤) := (To.ι ≫ graphIotaV L s₀ s₁).appTop (AffineSpace.coord S PUnit.unit)
  have hrelT : gT.appTop a₀ + tT * gT.appTop a₁ = 0 := by
    have h1 := (exists_factor_graphZ_iff (s₀ := s₀) (s₁ := s₁) (To.ι ≫ graphIotaV L s₀ s₁)).1
      ⟨To.ι, rfl⟩
    have h2 : (To.ι ≫ graphIotaV L s₀ s₁) ≫ lineToBase S = gT ≫ U.ι := by
      rw [hgT, Category.assoc]; rfl
    rw [h2] at h1
    exact (chart_criterion U e gT tT).1 h1
  have hπ : (To.ι ≫ graphIotaV L s₀ s₁) ≫ lineToBase S = gT ≫ U.ι := by
    rw [hgT, Category.assoc]; rfl
  -- the map `T ⟶ Spec Rg`
  let θ : Rg ⟶ Γ(To.toScheme, ⊤) :=
    CommRingCat.ofHom (pencilLift a₀ a₁ gT.appTop.hom tT hrelT)
  let ψ : To.toScheme ⟶ Spec Rg := To.toScheme.toSpecΓ ≫ Spec.map θ
  let u : Γ(U.toScheme, ⊤) ⟶ Rg := CommRingCat.ofHom (pencilC a₀ a₁)
  let τ : Rg := pencilX a₀ a₁
  have hψ : (Scheme.ΓSpecIso Rg).inv ≫ ψ.appTop = θ := by
    show (Scheme.ΓSpecIso Rg).inv ≫ (To.toScheme.toSpecΓ ≫ Spec.map θ).appTop = θ
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- the map `Spec Rg ⟶ T`
  let hQ : Spec Rg ⟶ U.toScheme := homOfRing (u ≫ (Scheme.ΓSpecIso Rg).inv)
  have hhQ : hQ.appTop = u ≫ (Scheme.ΓSpecIso Rg).inv := homOfRing_appTop _
  let tQ : Γ(Spec Rg, ⊤) := (Scheme.ΓSpecIso Rg).inv τ
  let zQ : Spec Rg ⟶ 𝔸(PUnit.{u+1}; S) :=
    AffineSpace.homOfVector (hQ ≫ U.ι) (fun _ => tQ)
  have hzQ1 : zQ ≫ lineToBase S = hQ ≫ U.ι := AffineSpace.homOfVector_over _ _
  have hzQ2 : zQ.appTop (AffineSpace.coord S PUnit.unit) = tQ :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have hrelQ : hQ.appTop a₀ + tQ * hQ.appTop a₁ = 0 := by
    rw [hhQ]
    have h0 := pencil_rel a₀ a₁
    show ((Scheme.ΓSpecIso Rg).inv).hom (u.hom a₀) +
      ((Scheme.ΓSpecIso Rg).inv).hom τ * ((Scheme.ΓSpecIso Rg).inv).hom (u.hom a₁) = 0
    rw [← map_mul, ← map_add]
    have : u.hom a₀ + τ * u.hom a₁ = 0 := h0
    rw [this, map_zero]
  obtain ⟨gQ, hgQ⟩ := (exists_factor_graphZ_iff (s₀ := s₀) (s₁ := s₁) zQ).2 (by
    rw [hzQ1, hzQ2]
    exact (chart_criterion U e hQ tQ).2 hrelQ)
  have hgQπ : gQ ≫ graphToS L s₀ s₁ = hQ ≫ U.ι := by
    rw [graphToS_eq, ← Category.assoc, hgQ, hzQ1]
  let φ : Spec Rg ⟶ To.toScheme :=
    IsOpenImmersion.lift To.ι gQ (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      show (graphToS L s₀ s₁).base (gQ.base x) ∈ U
      have := congrArg (fun f => f.base x) hgQπ
      simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
      rw [this]
      exact (hQ.base x).2)
  have hφ1 : φ ≫ To.ι = gQ := IsOpenImmersion.lift_fac _ _ _
  have hφ2 : φ ≫ gT = hQ := by
    rw [← cancel_mono U.ι, Category.assoc, hgT, ← Category.assoc, hφ1, hgQπ]
  have hψhQ : ψ ≫ hQ = gT := by
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, hhQ, Category.assoc, hψ]
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    show θ.hom (pencilC a₀ a₁ a) = gT.appTop.hom a
    exact pencilLift_C a₀ a₁ gT.appTop.hom tT hrelT a
  have hψτ' : ψ.appTop ((Scheme.ΓSpecIso Rg).inv τ) = tT := by
    have := congrArg (fun f => f.hom τ) hψ
    exact this.trans (pencilLift_X a₀ a₁ gT.appTop.hom tT hrelT)
  refine ⟨⟨ψ, φ, ?_, ?_⟩⟩
  · -- `ψ ≫ φ = 𝟙`
    apply (cancel_mono To.ι).1
    apply (cancel_mono (graphIotaV L s₀ s₁)).1
    simp only [Category.assoc, hφ1, hgQ, Category.id_comp]
    apply AffineSpace.hom_ext
    · rw [Category.assoc, hzQ1, ← Category.assoc, hψhQ, hπ]
    · intro i
      obtain rfl : i = PUnit.unit := rfl
      rw [Scheme.Hom.comp_appTop]
      show ψ.appTop (zQ.appTop _) = tT
      rw [hzQ2]
      exact hψτ'
  · -- `φ ≫ ψ = 𝟙`
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop]
    have hψC : ∀ a : Γ(U.toScheme, ⊤), ψ.appTop ((Scheme.ΓSpecIso Rg).inv (u a)) = gT.appTop a := by
      intro a
      have := congrArg (fun f => f.hom (pencilC a₀ a₁ a)) hψ
      exact this.trans (pencilLift_C a₀ a₁ gT.appTop.hom tT hrelT a)
    have hφC : ∀ a : Γ(U.toScheme, ⊤), φ.appTop (gT.appTop a) = (Scheme.ΓSpecIso Rg).inv (u a) := by
      intro a
      have h1 : hQ.appTop a = φ.appTop (gT.appTop a) := by
        rw [← hφ2, Scheme.Hom.comp_appTop]; rfl
      exact h1.symm.trans (congrArg (fun f => f.hom a) hhQ)
    have hφT : φ.appTop tT = tQ := by
      have h1 : φ ≫ To.ι ≫ graphIotaV L s₀ s₁ = zQ := by
        rw [← Category.assoc, hφ1, hgQ]
      have h2 := congrArg (fun f => f.appTop (AffineSpace.coord S PUnit.unit)) h1
      simp only [Scheme.Hom.comp_appTop] at h2
      exact h2.trans hzQ2
    have hk : (Scheme.ΓSpecIso Rg).inv ≫ ψ.appTop ≫ φ.appTop ≫ (Scheme.ΓSpecIso Rg).hom = 𝟙 Rg := by
      refine CommRingCat.hom_ext ?_
      refine pencil_hom_ext a₀ a₁ (fun a => ?_) ?_
      · show (Scheme.ΓSpecIso Rg).hom (φ.appTop (ψ.appTop ((Scheme.ΓSpecIso Rg).inv (u a)))) = _
        rw [hψC, hφC]
        exact congrArg (fun f => f.hom (u a)) (Iso.inv_hom_id (Scheme.ΓSpecIso Rg))
      · show (Scheme.ΓSpecIso Rg).hom (φ.appTop (ψ.appTop ((Scheme.ΓSpecIso Rg).inv τ))) = _
        rw [hψτ', hφT]
        exact congrArg (fun f => f.hom τ) (Iso.inv_hom_id (Scheme.ΓSpecIso Rg))
    apply (cancel_mono (Scheme.ΓSpecIso Rg).hom).1
    have := (Iso.inv_comp_eq (Scheme.ΓSpecIso Rg)).1 hk
    simpa using this

end ChartIso

section Vanishing

variable {S : Scheme.{u}} {L : S.Modules}
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  (U : S.Opens) [IsAffine U.toScheme]
  (e : (Scheme.Modules.pullback U.ι).obj L ≅ unitMod U.toScheme)

/-- A point of `U` lies in the zero set of `s` iff the function `chartFun s` lies in its prime. -/
theorem chart_vanishing (y : U.toScheme) (s : Γ(L, ⊤)) :
    U.ι.base y ∈ zeroSetOf L s ↔ chartFun U e s ∈ (U.toScheme.toSpecΓ.base y).asIdeal := by
  haveI : Stacks.Ample.IsInvertibleModule S L := inferInstance
  have h1 := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections U.ι L s
  have h2 := AlgebraicGeometry.Cube.nonvanishingLocus_hom_app_top_of_iso e
    (pullbackGlobalSections U.ι L s)
  have h3 := nonvanishingLocus_unit_eq_basicOpen' (Y := U.toScheme) (chartFun U e s)
  have h4 : y ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback U.ι).obj L)
      (pullbackGlobalSections U.ι L s) ↔ U.ι.base y ∈ Stacks.Ample.nonvanishingLocus L s := by
    rw [← h1]; rfl
  have h5 : y ∈ Stacks.Ample.nonvanishingLocus (unitMod U.toScheme) (chartFun U e s) ↔
      y ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback U.ι).obj L)
        (pullbackGlobalSections U.ι L s) := by
    rw [← h2]; rfl
  have h6 : y ∈ (U.toScheme.basicOpen (U := ⊤) (chartFun U e s) : Set U.toScheme) ↔
      y ∈ Stacks.Ample.nonvanishingLocus (unitMod U.toScheme) (chartFun U e s) := by
    rw [h3]
  have h7 : y ∈ (U.toScheme.basicOpen (U := ⊤) (chartFun U e s) : Set U.toScheme) ↔
      chartFun U e s ∉ (U.toScheme.toSpecΓ.base y).asIdeal := by
    rw [← Scheme.toSpecΓ_preimage_basicOpen]
    rfl
  show U.ι.base y ∉ Stacks.Ample.nonvanishingLocus L s ↔ _
  rw [← h4, ← h5, ← h6, h7]
  tauto

end Vanishing

section Final

variable {S : Scheme.{u}} {L : S.Modules}
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] {s₀ s₁ : Γ(L, ⊤)}

/-- **Local structure of `Γ` over `S`.**  Every point of `S` has an affine open neighbourhood `U` on
which `L` is trivial; with `a_i ∈ Γ(U)` the function representing `s_i|_U`, the part of `Γ` above `U`
is `Spec (Γ(U)[X] / (a₀ + a₁ X))`, and `a_i` lies in the prime of `y ∈ U` iff `s_i` vanishes at `y`. -/
theorem graphZ_chart' (x : S) :
    ∃ (U : S.Opens) (_ : IsAffine U.toScheme), x ∈ U ∧ ∃ a₀ a₁ : Γ(U.toScheme, ⊤),
      (∀ y : U.toScheme, U.ι.base y ∈ zeroSetOf L s₀ ↔
        a₀ ∈ (U.toScheme.toSpecΓ.base y).asIdeal) ∧
      (∀ y : U.toScheme, U.ι.base y ∈ zeroSetOf L s₁ ↔
        a₁ ∈ (U.toScheme.toSpecΓ.base y).asIdeal) ∧
      Nonempty ((graphToS L s₀ s₁ ⁻¹ᵁ U).toScheme ≅
        Spec (CommRingCat.of (PencilRing a₀ a₁))) := by
  haveI : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L := ‹_›
  obtain ⟨U, eU, hxU, -⟩ := exists_affine_frame_subset S L x ⊤ trivial
  haveI : IsAffine U.1.toScheme := U.2
  let e : (Scheme.Modules.pullback U.1.ι).obj L ≅ unitMod U.1.toScheme :=
    ((Scheme.Modules.restrictFunctorIsoPullback U.1.ι).app L).symm ≪≫ frameIsoOnOpen S L eU
  haveI : SheafOfModules.IsInvertible U.1.toScheme.presheaf U.1.toScheme.ringCatSheaf.2
      ((Scheme.Modules.pullback U.1.ι).obj L) := inferInstance
  exact ⟨U.1, inferInstance, hxU, chartFun U.1 e s₀, chartFun U.1 e s₁,
    fun y => chart_vanishing U.1 e y s₀, fun y => chart_vanishing U.1 e y s₁, chart_iso U.1 e⟩

end Final

end KLOS.Lsim

end
