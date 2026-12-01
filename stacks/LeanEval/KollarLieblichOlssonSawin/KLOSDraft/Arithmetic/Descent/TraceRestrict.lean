module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrictAux1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrictAux3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrictAux4

set_option maxSynthPendingDepth 3

/-!
# Restriction of constant pairs along base maps (for `exists_chow_trace'` and `lam_factor`)

For an injective `k`-algebra map `ρ : R₁ →ₐ[k] R₂` of domains and abelian schemes `𝒥₁/R₁`,
`𝒥₂/R₂` with an identification `𝒥₂ ≅ ρ^*𝒥₁` (`BaseData`), a constant pair `(B, τ)` over `Spec R₁`
restricts to the constant pair `(B, ρ^*τ)` over `Spec R₂`.  Special cases: `ρ` a localisation map
(`𝒥₂ = Jloc g 𝒥₁` on the nose) and `ρ` an isomorphism (transport).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] [Algebra k R₁]
  [Algebra k R₂]

/-- `Spec R₂ ⟶ Spec R₁` of a `k`-algebra map. -/
abbrev specMap (ρ : R₁ →ₐ[k] R₂) : Spec (CommRingCat.of R₂) ⟶ Spec (CommRingCat.of R₁) :=
  Spec.map (CommRingCat.ofHom ρ.toRingHom)

/-- An identification `𝒥₂ ≅ ρ^*𝒥₁` of group schemes. -/
structure BaseData (ρ : R₁ →ₐ[k] R₂) (J₁ : Over (Spec (CommRingCat.of R₁))) [GrpObj J₁]
    (J₂ : Over (Spec (CommRingCat.of R₂))) [GrpObj J₂] where
  e : J₂ ≅ (Over.pullback (specMap ρ)).obj J₁
  isMonHom : IsMonHom e.hom

/-- The projection `𝒥₂ ⟶ 𝒥₁` of the base-change square. -/
def BaseData.proj {ρ : R₁ →ₐ[k] R₂} {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂) :
    J₂.left ⟶ J₁.left :=
  D.e.hom.left ≫ pullback.fst J₁.hom (specMap ρ)

theorem BaseData.proj_comp {ρ : R₁ →ₐ[k] R₂} {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂) :
    D.proj ≫ J₁.hom = J₂.hom ≫ specMap ρ := by
  unfold BaseData.proj
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  congr 1
  exact Over.w D.e.hom

theorem BaseData.proj_preimage {ρ : R₁ →ₐ[k] R₂} {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂)
    (W : (Spec (CommRingCat.of R₁)).Opens) :
    D.proj ⁻¹ᵁ (J₁.hom ⁻¹ᵁ W) = J₂.hom ⁻¹ᵁ (specMap ρ ⁻¹ᵁ W) := by
  ext x
  show J₁.hom (D.proj x) ∈ W ↔ specMap ρ (J₂.hom x) ∈ W
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, D.proj_comp]

variable [IsDomain R₁] [IsDomain R₂]

theorem specMap_comp_specStruct (ρ : R₁ →ₐ[k] R₂) :
    specMap ρ ≫ specStruct k R₁ = specStruct k R₂ := by
  unfold specStruct specMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact ρ.commutes x

/-- the canonical map `(X × U₂) ⟶ (X × U₁)` over `Spec ρ`. -/
def qMapρ (ρ : R₁ →ₐ[k] R₂) (X : Over (Spec (CommRingCat.of k))) :
    ((baseChangeFun k R₂).obj X).left ⟶ ((baseChangeFun k R₁).obj X).left :=
  pullback.map X.hom (specStruct k R₂) X.hom (specStruct k R₁) (𝟙 _) (specMap ρ)
    (𝟙 _) (by simp) (by simp [specMap_comp_specStruct])

theorem specMap_comp_hom (ρ : R₁ →ₐ[k] R₂) :
    specMap ρ ≫ (Over.mk (specStruct k R₁)).hom = (Over.mk (specStruct k R₂)).hom :=
  specMap_comp_specStruct ρ

-- The restricted homomorphism `τ₂ : B ×_k U₂ ⟶ 𝒥₂`: `B ×_k U₂ ≅ ρ^*(B ×_k U₁) ⟶ ρ^*𝒥₁ ≅ 𝒥₂`
-- (notation for `gresτ`, the generic form in `TraceRestrictAux3`).
local macro:max "resτ " ρ:term:max D:term:max : term =>
  `(gresτ (X := (Over.mk (specStruct k _)).left) (Y := (Over.mk (specStruct k _)).left)
    (Z := Spec (CommRingCat.of k)) (specMap $ρ) (Over.mk (specStruct k _)).hom
    (Over.mk (specStruct k _)).hom (specMap_comp_hom $ρ) ($D).e)

theorem resτ_isMonHom (ρ : R₁ →ₐ[k] R₂) {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂)
    {B : Over (Spec (CommRingCat.of k))} [GrpObj B] (τ : (Over.pullback (Over.mk (specStruct k R₁)).hom).obj B ⟶ J₁)
    [IsMonHom τ] : IsMonHom (resτ ρ D τ) := by
  haveI := D.isMonHom
  exact gresτ_isMonHom _ _ _ _ D.e τ

theorem resτ_pow (ρ : R₁ →ₐ[k] R₂) {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂)
    {B : Over (Spec (CommRingCat.of k))} [GrpObj B] (τ : (Over.pullback (Over.mk (specStruct k R₁)).hom).obj B ⟶ J₁)
    (n : ℕ) : resτ ρ D (τ ^ n) = resτ ρ D τ ^ n := by
  haveI := D.isMonHom
  exact gresτ_pow _ _ _ _ D.e τ n

theorem resτ_comp (ρ : R₁ →ₐ[k] R₂) {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂)
    {B B' : Over (Spec (CommRingCat.of k))} [GrpObj B] [GrpObj B'] (h : B' ⟶ B)
    (τ : (Over.pullback (Over.mk (specStruct k R₁)).hom).obj B ⟶ J₁) :
    resτ ρ D ((Over.pullback (Over.mk (specStruct k R₁)).hom).map h ≫ τ) =
      (Over.pullback (Over.mk (specStruct k R₂)).hom).map h ≫ resτ ρ D τ :=
  gresτ_comp (X := (Over.mk (specStruct k R₂)).left) (Y := (Over.mk (specStruct k R₁)).left)
    (Z := Spec (CommRingCat.of k)) (specMap ρ) (Over.mk (specStruct k R₁)).hom
    (Over.mk (specStruct k R₂)).hom (specMap_comp_hom ρ) D.e h τ

theorem resτ_isPullback (ρ : R₁ →ₐ[k] R₂) {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂)
    {B : Over (Spec (CommRingCat.of k))} [GrpObj B] (τ : (Over.pullback (Over.mk (specStruct k R₁)).hom).obj B ⟶ J₁) :
    IsPullback (((natIsoGen (specMap ρ) (Over.mk (specStruct k R₁)).hom
        (Over.mk (specStruct k R₂)).hom (specMap_comp_hom ρ)).hom.app B).left ≫
        pullback.fst ((Over.pullback (Over.mk (specStruct k R₁)).hom).obj B).hom (specMap ρ))
      (resτ ρ D τ).left τ.left D.proj :=
  gresτ_isPullback _ _ _ _ D.e τ

theorem resPair_isConst (ρ : R₁ →ₐ[k] R₂) (hρ : Function.Injective ρ)
    {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁] [IsAbelianScheme J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂)
    (p : CPair (Over.mk (specStruct k R₁)) J₁) :
    IsConstantPair (Over.mk (specStruct k R₂)) J₂ p.B (resτ ρ D p.τ) := by
  haveI : IsMonHom p.τ := p.isConst.isMonHom
  refine ⟨p.isConst.abelianVariety, resτ_isMonHom ρ D p.τ, ?_⟩
  obtain ⟨W, hW, hfin⟩ := p.isConst.finiteGenericKernel
  refine ⟨specMap ρ ⁻¹ᵁ W, preimage_nonempty_of_injective ρ.toRingHom hρ W hW, ?_⟩
  have := isFinite_restrict_of_isPullback (resτ_isPullback ρ D p.τ) (J₁.hom ⁻¹ᵁ W) hfin
  rwa [D.proj_preimage] at this

/-- **Restriction of a constant pair** along an injective `k`-algebra map. -/
def resPair (ρ : R₁ →ₐ[k] R₂) (hρ : Function.Injective ρ) {J₁ : Over (Spec (CommRingCat.of R₁))}
    [GrpObj J₁] [IsAbelianScheme J₁] {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂]
    (D : BaseData ρ J₁ J₂)
    (p : CPair (Over.mk (specStruct k R₁)) J₁) : CPair (Over.mk (specStruct k R₂)) J₂ :=
  ⟨p.B, resτ ρ D p.τ, resPair_isConst ρ hρ D p⟩

theorem resPair_B (ρ : R₁ →ₐ[k] R₂) (hρ : Function.Injective ρ)
    {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁] [IsAbelianScheme J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂)
    (p : CPair (Over.mk (specStruct k R₁)) J₁) : (resPair ρ hρ D p).B = p.B := rfl

theorem CPair.le_mk {U : Over (Spec (.of k))} {𝒥 : Over U.left} [GrpObj 𝒥]
    (B B' : Over (Spec (.of k))) [GrpObj B] [GrpObj B'] (τ : constOver U B ⟶ 𝒥)
    (τ' : constOver U B' ⟶ 𝒥) (h : IsConstantPair U 𝒥 B τ) (h' : IsConstantPair U 𝒥 B' τ')
    (n : ℕ) (u : B ⟶ B') (hn : 0 < n) (hu : IsMonHom u)
    (e : τ ^ n = (Over.pullback U.hom).map u ≫ τ') :
    (⟨B, τ, h⟩ : CPair U 𝒥).Le ⟨B', τ', h'⟩ :=
  ⟨n, u, hn, hu, e⟩

/-- Restriction preserves the factorisation preorder. -/
theorem resPair_τ (ρ : R₁ →ₐ[k] R₂) (hρ : Function.Injective ρ)
    {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁] [IsAbelianScheme J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂)
    (p : CPair (Over.mk (specStruct k R₁)) J₁) : (resPair ρ hρ D p).τ = resτ ρ D p.τ := rfl

theorem resPair_le (ρ : R₁ →ₐ[k] R₂) (hρ : Function.Injective ρ)
    {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁] [IsAbelianScheme J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂)
    {p q : CPair (Over.mk (specStruct k R₁)) J₁} (h : p.Le q) :
    (resPair ρ hρ D p).Le (resPair ρ hρ D q) := by
  obtain ⟨n, h, hn, hh, e⟩ := h
  have a := resτ_pow ρ D p.τ n
  have b := congrArg (fun x => resτ ρ D x) e
  have c := resτ_comp ρ D h q.τ
  exact CPair.le_mk p.B q.B _ _ _ _ n h hn hh (a.symm.trans (b.trans c))

/-- Compatibility of the restricted `τ` with the projection `ρ^*𝒥₁ ⟶ 𝒥₁`. -/
theorem resPair_τ_fst (ρ : R₁ →ₐ[k] R₂) (hρ : Function.Injective ρ)
    {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁] [IsAbelianScheme J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂)
    (p : CPair (Over.mk (specStruct k R₁)) J₁) :
    (resPair ρ hρ D p).τ.left ≫ D.e.hom.left ≫ pullback.fst J₁.hom (specMap ρ) =
      qMapρ ρ p.B ≫ p.τ.left := by
  have h := (resτ_isPullback ρ D p.τ).w
  rw [natIsoGen_fst'] at h
  exact h.symm

/-! ### Functoriality and isomorphisms (needed for `exists_chow_trace'`) -/

/-- A morphism into `𝒥₂` is determined by its composite with `proj` (since `ρ^*𝒥₁` is a pullback). -/
theorem BaseData.hom_ext {ρ : R₁ →ₐ[k] R₂} {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂)
    {T : Over (Spec (CommRingCat.of R₂))} {x y : T ⟶ J₂}
    (h : x.left ≫ D.proj = y.left ≫ D.proj) : x = y := by
  apply Over.OverMorphism.ext
  have hw := Over.w D.e.hom
  have hx := Over.w x
  have hy := Over.w y
  have h2 : x.left ≫ D.e.hom.left = y.left ≫ D.e.hom.left := by
    apply pullback.hom_ext
    · simpa [BaseData.proj] using h
    · have hs : D.e.hom.left ≫ pullback.snd J₁.hom (specMap ρ) = J₂.hom := hw
      rw [Category.assoc, Category.assoc, hs, hx, hy]
  exact (cancel_mono D.e.hom.left).1 h2

theorem specMap_comp_alg {R₃ : Type u} [CommRing R₃] [Algebra k R₃]
    (ρ₁₂ : R₁ →ₐ[k] R₂) (ρ₂₃ : R₂ →ₐ[k] R₃) :
    specMap (ρ₂₃.comp ρ₁₂) = specMap ρ₂₃ ≫ specMap ρ₁₂ := by
  unfold specMap
  rw [← Spec.map_comp]
  rfl

theorem qMapρ_comp {R₃ : Type u} [CommRing R₃] [Algebra k R₃] [IsDomain R₃]
    (ρ₁₂ : R₁ →ₐ[k] R₂) (ρ₂₃ : R₂ →ₐ[k] R₃) (ρ₁₃ : R₁ →ₐ[k] R₃) (hρ : ρ₂₃.comp ρ₁₂ = ρ₁₃)
    (X : Over (Spec (CommRingCat.of k))) :
    qMapρ ρ₁₃ X = qMapρ ρ₂₃ X ≫ qMapρ ρ₁₂ X := by
  subst hρ
  apply pullback.hom_ext
  · simp [qMapρ]
  · simp [qMapρ, specMap_comp_alg]

theorem resτ_proj (ρ : R₁ →ₐ[k] R₂) {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂)
    {B : Over (Spec (CommRingCat.of k))} [GrpObj B]
    (τ : (Over.pullback (Over.mk (specStruct k R₁)).hom).obj B ⟶ J₁) :
    (resτ ρ D τ).left ≫ D.proj = qMapρ ρ B ≫ τ.left := by
  have h := (resτ_isPullback ρ D τ).w
  rw [natIsoGen_fst'] at h
  exact h.symm

theorem resτ_comp_res {R₃ : Type u} [CommRing R₃] [Algebra k R₃] [IsDomain R₃]
    (ρ₁₂ : R₁ →ₐ[k] R₂) (ρ₂₃ : R₂ →ₐ[k] R₃) (ρ₁₃ : R₁ →ₐ[k] R₃) (hρ : ρ₂₃.comp ρ₁₂ = ρ₁₃)
    {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂]
    {J₃ : Over (Spec (CommRingCat.of R₃))} [GrpObj J₃]
    (D₁₂ : BaseData ρ₁₂ J₁ J₂) (D₂₃ : BaseData ρ₂₃ J₂ J₃) (D₁₃ : BaseData ρ₁₃ J₁ J₃)
    (hcompat : D₁₃.proj = D₂₃.proj ≫ D₁₂.proj)
    {B : Over (Spec (CommRingCat.of k))} [GrpObj B]
    (τ : (Over.pullback (Over.mk (specStruct k R₁)).hom).obj B ⟶ J₁) :
    resτ ρ₁₃ D₁₃ τ = resτ ρ₂₃ D₂₃ (resτ ρ₁₂ D₁₂ τ) := by
  apply D₁₃.hom_ext
  have e1 := resτ_proj ρ₁₃ D₁₃ τ
  have e2 := resτ_proj ρ₂₃ D₂₃ (resτ ρ₁₂ D₁₂ τ)
  have e3 := resτ_proj ρ₁₂ D₁₂ τ
  have e4 := qMapρ_comp ρ₁₂ ρ₂₃ ρ₁₃ hρ B
  rw [e1, hcompat, ← Category.assoc, e2, Category.assoc, e3, e4, Category.assoc]

theorem CPair.le_of_τ_eq {U : Over (Spec (.of k))} {𝒥 : Over U.left} [GrpObj 𝒥]
    (B : Over (Spec (.of k))) [GrpObj B] (τ τ' : constOver U B ⟶ 𝒥)
    (h : IsConstantPair U 𝒥 B τ) (h' : IsConstantPair U 𝒥 B τ') (e : τ = τ') :
    (⟨B, τ, h⟩ : CPair U 𝒥).Le ⟨B, τ', h'⟩ :=
  ⟨1, 𝟙 B, one_pos, inferInstance, by
    show τ ^ 1 = (Over.pullback U.hom).map (𝟙 B) ≫ τ'
    rw [pow_one, CategoryTheory.Functor.map_id, Category.id_comp]; exact e⟩

/-- Restriction is functorial up to `Le`-equivalence, provided the three identifications of
`𝒥` are compatible (`proj` of the composite is the composite of the `proj`s; an `e`
is determined by its `proj`, since `ρ^*𝒥₁` is a pullback). -/
theorem resPair_comp {R₃ : Type u} [CommRing R₃] [Algebra k R₃] [IsDomain R₃]
    (ρ₁₂ : R₁ →ₐ[k] R₂) (h₁₂ : Function.Injective ρ₁₂) (ρ₂₃ : R₂ →ₐ[k] R₃)
    (h₂₃ : Function.Injective ρ₂₃) (ρ₁₃ : R₁ →ₐ[k] R₃) (h₁₃ : Function.Injective ρ₁₃)
    (hρ : ρ₂₃.comp ρ₁₂ = ρ₁₃)
    {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁] [IsAbelianScheme J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] [IsAbelianScheme J₂]
    {J₃ : Over (Spec (CommRingCat.of R₃))} [GrpObj J₃]
    (D₁₂ : BaseData ρ₁₂ J₁ J₂) (D₂₃ : BaseData ρ₂₃ J₂ J₃) (D₁₃ : BaseData ρ₁₃ J₁ J₃)
    (hcompat : D₁₃.proj = D₂₃.proj ≫ D₁₂.proj)
    (p : CPair (Over.mk (specStruct k R₁)) J₁) :
    (resPair ρ₁₃ h₁₃ D₁₃ p).Le (resPair ρ₂₃ h₂₃ D₂₃ (resPair ρ₁₂ h₁₂ D₁₂ p)) ∧
      (resPair ρ₂₃ h₂₃ D₂₃ (resPair ρ₁₂ h₁₂ D₁₂ p)).Le (resPair ρ₁₃ h₁₃ D₁₃ p) := by
  have key := resτ_comp_res ρ₁₂ ρ₂₃ ρ₁₃ hρ D₁₂ D₂₃ D₁₃ hcompat p.τ
  exact ⟨CPair.le_of_τ_eq p.B _ _ _ _ key, CPair.le_of_τ_eq p.B _ _ _ _ key.symm⟩

section Inverse

variable (ρ : R₁ ≃ₐ[k] R₂) {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
  {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂]

theorem specMap_symm_comp_specMap :
    specMap ρ.symm.toAlgHom ≫ specMap ρ.toAlgHom = 𝟙 _ := by
  unfold specMap
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  simp

theorem specMap_comp_specMap_symm :
    specMap ρ.toAlgHom ≫ specMap ρ.symm.toAlgHom = 𝟙 _ := by
  unfold specMap
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  simp

/-- The inverse identification `𝒥₁ ≅ (ρ⁻¹)^*𝒥₂` of a `BaseData` along a ring isomorphism. -/
def BaseData.inv (D : BaseData ρ.toAlgHom J₁ J₂) : BaseData ρ.symm.toAlgHom J₂ J₁ where
  e := (thetaGen (specMap ρ.symm.toAlgHom) (specMap ρ.toAlgHom)
      (specMap_symm_comp_specMap ρ)).app J₁ ≪≫
    (Over.pullback (specMap ρ.symm.toAlgHom)).mapIso D.e.symm
  isMonHom := by
    haveI := D.isMonHom
    haveI : IsMonHom D.e.inv := inferInstance
    haveI h1 := thetaGen_isMonHom (specMap ρ.symm.toAlgHom) (specMap ρ.toAlgHom)
      (specMap_symm_comp_specMap ρ) J₁
    exact instIsMonHomComp (show J₁ ⟶ (Over.pullback (specMap ρ.symm.toAlgHom)).obj
      ((Over.pullback (specMap ρ.toAlgHom)).obj J₁) from (thetaGen (specMap ρ.symm.toAlgHom)
        (specMap ρ.toAlgHom) (specMap_symm_comp_specMap ρ)).hom.app J₁)
      ((Over.pullback (specMap ρ.symm.toAlgHom)).map D.e.inv)

theorem BaseData.inv_proj_comp (D : BaseData ρ.toAlgHom J₁ J₂) :
    (BaseData.inv ρ D).proj ≫ D.proj = 𝟙 _ := by
  have h1 := thetaGen_fst (specMap ρ.symm.toAlgHom) (specMap ρ.toAlgHom)
    (specMap_symm_comp_specMap ρ) J₁
  have h2 := (KLOS.AV.isPullback_pullback_map (specMap ρ.symm.toAlgHom) D.e.inv).w
  have h3 : D.e.inv.left ≫ D.e.hom.left = 𝟙 _ := by
    rw [← Over.comp_left, D.e.inv_hom_id]; rfl
  unfold BaseData.proj
  show (((thetaGen (specMap ρ.symm.toAlgHom) (specMap ρ.toAlgHom)
      (specMap_symm_comp_specMap ρ)).hom.app J₁ ≫ (Over.pullback (specMap ρ.symm.toAlgHom)).map
        D.e.inv).left ≫ pullback.fst J₂.hom (specMap ρ.symm.toAlgHom)) ≫
      (D.e.hom.left ≫ pullback.fst J₁.hom (specMap ρ.toAlgHom)) = 𝟙 _
  rw [Over.comp_left, Category.assoc, Category.assoc]
  erw [← Category.assoc (Over.Hom.left ((Over.pullback (specMap ρ.symm.toAlgHom)).map D.e.inv))]
  erw [← h2, Category.assoc (pullback.fst _ _) D.e.inv.left, ← Category.assoc D.e.inv.left,
    h3, Category.id_comp]
  exact h1

theorem BaseData.proj_comp_inv (D : BaseData ρ.toAlgHom J₁ J₂) :
    D.proj ≫ (BaseData.inv ρ D).proj = 𝟙 _ := by
  haveI : IsIso (specMap ρ.toAlgHom) :=
    ⟨specMap ρ.symm.toAlgHom, specMap_comp_specMap_symm ρ, specMap_symm_comp_specMap ρ⟩
  haveI : IsIso D.e.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso D.e).hom)
  haveI : IsIso D.proj := by unfold BaseData.proj; infer_instance
  rw [← cancel_mono D.proj, Category.assoc, BaseData.inv_proj_comp, Category.comp_id,
    Category.id_comp]

theorem specMap_id_alg : specMap (AlgHom.id k R₁) = 𝟙 _ := by
  unfold specMap
  rw [← Spec.map_id]
  rfl

theorem qMapρ_id (X : Over (Spec (CommRingCat.of k))) : qMapρ (AlgHom.id k R₁) X = 𝟙 _ := by
  apply pullback.hom_ext
  · simp [qMapρ]
  · simp [qMapρ, specMap_id_alg]

theorem qMapρ_comp_symm (X : Over (Spec (CommRingCat.of k))) :
    qMapρ ρ.toAlgHom X ≫ qMapρ ρ.symm.toAlgHom X = 𝟙 _ := by
  have h := qMapρ_comp ρ.symm.toAlgHom ρ.toAlgHom (AlgHom.id k R₂) (by ext; simp) X
  rw [qMapρ_id] at h
  exact h.symm

theorem resτ_res_symm (D : BaseData ρ.toAlgHom J₁ J₂) {B : Over (Spec (CommRingCat.of k))}
    [GrpObj B] (τ : (Over.pullback (Over.mk (specStruct k R₂)).hom).obj B ⟶ J₂) :
    resτ ρ.toAlgHom D (resτ ρ.symm.toAlgHom (BaseData.inv ρ D) τ) = τ := by
  apply D.hom_ext
  have e1 := resτ_proj ρ.toAlgHom D (resτ ρ.symm.toAlgHom (BaseData.inv ρ D) τ)
  have e2 := resτ_proj ρ.symm.toAlgHom (BaseData.inv ρ D) τ
  have e3 := BaseData.inv_proj_comp ρ D
  have e4 := qMapρ_comp_symm ρ B
  calc _ = qMapρ ρ.toAlgHom B ≫ (resτ ρ.symm.toAlgHom (BaseData.inv ρ D) τ).left := e1
    _ = qMapρ ρ.toAlgHom B ≫ ((resτ ρ.symm.toAlgHom (BaseData.inv ρ D) τ).left ≫
          (BaseData.inv ρ D).proj) ≫ D.proj := by rw [Category.assoc, e3, Category.comp_id]
    _ = qMapρ ρ.toAlgHom B ≫ (qMapρ ρ.symm.toAlgHom B ≫ τ.left) ≫ D.proj := by rw [e2]
    _ = (qMapρ ρ.toAlgHom B ≫ qMapρ ρ.symm.toAlgHom B) ≫ τ.left ≫ D.proj := by
          simp only [Category.assoc]
    _ = τ.left ≫ D.proj := by rw [e4, Category.id_comp]

end Inverse

/-- Along a ring isomorphism restriction is essentially surjective and reflects `Le`: for
every pair `q` over `R₂` there is a pair `p` over `R₁` with `res p ≃ q`. -/
theorem resPair_iso_surj (ρ : R₁ ≃ₐ[k] R₂) {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
    [IsAbelianScheme J₁] {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂]
    [IsAbelianScheme J₂] (D : BaseData ρ.toAlgHom J₁ J₂)
    (q : CPair (Over.mk (specStruct k R₂)) J₂) :
    ∃ p : CPair (Over.mk (specStruct k R₁)) J₁,
      (resPair ρ.toAlgHom ρ.injective D p).Le q ∧ q.Le (resPair ρ.toAlgHom ρ.injective D p) := by
  have key := resτ_res_symm ρ D q.τ
  exact ⟨resPair ρ.symm.toAlgHom ρ.symm.injective (BaseData.inv ρ D) q,
    CPair.le_of_τ_eq q.B _ _ _ _ key, CPair.le_of_τ_eq q.B _ _ _ _ key.symm⟩

end KLOS.Descent

end
