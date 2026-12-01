module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpecK
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Conc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrictAux3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Sections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123PtsBC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeSections
public import StacksFrontier.RingTheory.Smooth.Normal

set_option maxSynthPendingDepth 3

/-!
# Finite generation of `J₂(K') / trF τ` from `J₁(R) = τ₀B(Fb)·⟨G⟩`

Split out of `E123NodesPair.lean` (which cannot be built before the Lang–Néron import cycle is cut).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory TensorProduct KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak

universe u

namespace KLOS.Descent.E123

section PiEquiv

variable {R K' : Type u} [CommRing R] [Field K'] [Algebra R K']
  {J₁ : Over (Spec (CommRingCat.of R))} [GrpObj J₁]
  {J₂ : Over (Spec (CommRingCat.of K'))} [GrpObj J₂]
  (e : J₂ ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K')))).obj J₁)
  [IsMonHom e.hom]

/-- `J₂(K') ≃* J₁(K')` for `J₂ ≅ J₁ ⊗ K'`. -/
def piEquiv : (ptsOver K' K' ⟶ J₂) ≃* PtsAt J₁ (algebraMap R K') :=
  letI : GrpObj ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K')))).obj J₁) :=
    pullbackGrp _ J₁
  ({ toFun := fun s => s ≫ e.hom
     invFun := fun s => s ≫ e.inv
     left_inv := fun s => by simp
     right_inv := fun s => by simp
     map_mul' := fun a b => MonObj.mul_comp a b e.hom } :
    (ptsOver K' K' ⟶ J₂) ≃* (ptsOver K' K' ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K')))).obj J₁)).trans
    ((ptsPullback (algebraMap R K') J₁ (RingHom.id K')))

end PiEquiv

section Key

variable {Fb K' R : Type u} [Field Fb] [Field K'] [CommRing R] [Algebra Fb R] [Algebra R K']
  [Algebra Fb K'] [IsScalarTower Fb R K']
  {B : Over (Spec (CommRingCat.of Fb))} [GrpObj B]
  {J₁ : Over (Spec (CommRingCat.of R))} [GrpObj J₁]
  {J₂ : Over (Spec (CommRingCat.of K'))} [GrpObj J₂]
  (e : J₂ ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K')))).obj J₁)
  [IsMonHom e.hom] (τ₀ : (baseChangeFun Fb R).obj B ⟶ J₁)

theorem liftPt_natIsoGen_fst (a : constPts B K') :
    (liftPt (A := K') a ≫ (natIsoGen (Spec.map (CommRingCat.ofHom (algebraMap R K')))
      (specStruct Fb R) (specStruct Fb K') (specK_comp Fb K' R)).hom.app B).left ≫
        pullback.fst ((Over.pullback (specStruct Fb R)).obj B).hom
          (Spec.map (CommRingCat.ofHom (algebraMap R K'))) =
      (liftPt (A := R) a).left := by
    rw [Over.comp_left, Category.assoc, natIsoGen_fst']
    apply pullback.hom_ext
    · simp only [qMapGen, Category.assoc, pullback.map_fst, Category.comp_id]
      rw [liftPt_left_fst, liftPt_left_fst]
    · simp only [qMapGen, Category.assoc, pullback.map_snd]
      rw [liftPt_left_snd (A := R) a, ← Category.assoc, liftPt_left_snd (A := K') a,
        ← Spec.map_comp]
      congr 1

theorem gresτ_comp_hom {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (s : X ⟶ Z) (h : f ≫ g = s)
    {B : Over Z} [GrpObj B] {J₁ : Over Y} [GrpObj J₁] {J₂ : Over X} [GrpObj J₂]
    (e : J₂ ≅ (Over.pullback f).obj J₁) (τ : (Over.pullback g).obj B ⟶ J₁) :
    gresτ f g s h e τ ≫ e.hom = (natIsoGen f g s h).hom.app B ≫ (Over.pullback f).map τ := by
  rw [gresτ, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem piEquiv_left (x : ptsOver K' K' ⟶ J₂) :
    (piEquiv e x).left = (((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R K')))).homEquiv
      _ J₁).symm (x ≫ e.hom)).left := by
  simp [piEquiv, ptsPullback, pullbackHomEquiv, precompIsoEquiv]
  rfl

/-- Under `J₂(K') ≃ J₁(K')`, `gresτ τ₀` evaluated at `a` is `τ₀` evaluated at `a`. -/
theorem piEquiv_evalAt (a : constPts B K') :
    piEquiv e (evalAt (A := K') (gresτ (Spec.map (CommRingCat.ofHom (algebraMap R K')))
      (specStruct Fb R) (specStruct Fb K') (specK_comp Fb K' R) e τ₀) a) =
      evalAt (A := R) τ₀ a := by
  have h1 := liftPt_natIsoGen_fst (Fb := Fb) (R := R) (K' := K') (B := B) a
  apply Over.OverMorphism.ext
  rw [piEquiv_left]
  have h3 : evalAt (A := K') (gresτ (Spec.map (CommRingCat.ofHom (algebraMap R K')))
      (specStruct Fb R) (specStruct Fb K') (specK_comp Fb K' R) e τ₀) a ≫ e.hom =
      liftPt a ≫ (natIsoGen (Spec.map (CommRingCat.ofHom (algebraMap R K')))
      (specStruct Fb R) (specStruct Fb K') (specK_comp Fb K' R)).hom.app B ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K')))).map τ₀ :=
    (Category.assoc _ _ _).trans (congrArg (liftPt a ≫ ·) (gresτ_comp_hom _ _ _ _ e τ₀))
  rw [h3, Adjunction.homEquiv_counit, Over.comp_left]
  simp only [Over.mapPullbackAdj_counit_app, Over.map_map_left, Over.pullback_obj_left]
  have h2 : ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K')))).map τ₀).left ≫
      pullback.fst J₁.hom (Spec.map (CommRingCat.ofHom (algebraMap R K'))) =
      pullback.fst _ (Spec.map (CommRingCat.ofHom (algebraMap R K'))) ≫ τ₀.left := by
    simp
    all_goals (exact pullback.lift_fst _ _ _)
  simp only [Over.comp_left, Over.homMk_left, Category.assoc]
  rw [h2, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ Over.Hom.left τ₀) h1

/-- The multiplication `R ⊗_Fb Fb → K'`. -/
def mulHom (Fb K' R : Type u) [Field Fb] [Field K'] [CommRing R] [Algebra Fb R] [Algebra R K']
    [Algebra Fb K'] [IsScalarTower Fb R K'] : R ⊗[Fb] Fb →ₐ[Fb] K' :=
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom Fb R K') (Algebra.ofId Fb K')
    (fun _ _ => Commute.all _ _)

theorem mulHom_comp_baseChangeHom :
    (mulHom Fb K' R).toRingHom.comp (baseChangeHom (k := Fb) (A := R) Fb) = algebraMap R K' := by
  ext r
  simp [mulHom, baseChangeHom, Algebra.TensorProduct.algebraMap_apply]

theorem mulHom_comp_includeRight :
    (mulHom Fb K' R).comp (Algebra.TensorProduct.includeRight (R := Fb) (A := R) (B := Fb)) =
      Algebra.ofId Fb K' := by
  ext

/-- Naturality: `J₂(K') ≃ J₁(K')` intertwines `trF τ` with `traceAt τ₀` followed by the
multiplication `R ⊗ Fb → K'`. -/
theorem piEquiv_trF (τ : (baseChangeFun Fb K').obj B ⟶ J₂) [IsMonHom τ]
    (hτ' : τ = gresτ (Spec.map (CommRingCat.ofHom (algebraMap R K'))) (specStruct Fb R)
      (specStruct Fb K') (specK_comp Fb K' R) e τ₀) (b : Pts B Fb) :
    piEquiv e (Additive.toMul (trF τ b)) =
      PtsAt.map J₁ (mulHom Fb K' R).toRingHom (mulHom_comp_baseChangeHom)
        (traceAt B J₁ τ₀ (Additive.toMul b)) := by
  subst hτ'
  unfold traceAt
  rw [evalAt_natural (mulHom Fb K' R) mulHom_comp_baseChangeHom τ₀, constPtsMap_comp,
    mulHom_comp_includeRight, ← piEquiv_evalAt e τ₀]
  rfl

end Key

section Main

variable {Fb K' R : Type u} [Field Fb] [Field K'] [CommRing R] [Algebra Fb R] [Algebra R K']
  [Algebra Fb K'] [IsScalarTower Fb R K']

/-- **Finite generation of the cokernel.**  `R` a smooth `Fb`-domain of dimension `≤ 1`
with fraction field `K'`, `J₁` an abelian scheme over `R`, and the output `J₁(R) = τ₀B(Fb)·⟨G⟩`
of `lang_neron_hfg_curve`.  Then `J₂(K')/trF τ` is finitely generated.
Proof: `ofSection_surjective` (`E123Sections.lean`) identifies `J₁(R) ≅ J₁(K')`; the adjunction
`Over.map ⊣ Over.pullback` identifies `J₁(K')` with `J₂(K')` (`piEquiv`); under this
`traceAt B J₁ τ₀ a` corresponds to `trF τ a` (`piEquiv_trF`); so the quotient is generated by the
images of `G`. -/
theorem fg_quotient_gresτ [CharZero Fb] [IsAlgClosed Fb] [IsDomain R] [Algebra.Smooth Fb R]
    [Ring.KrullDimLE 1 R] [IsFractionRing R K']
    {B : Over (Spec (CommRingCat.of Fb))} [GrpObj B]
    {J₁ : Over (Spec (CommRingCat.of R))} [GrpObj J₁] [IsCommMonObj J₁] [IsAbelianScheme J₁]
    {J₂ : Over (Spec (CommRingCat.of K'))} [GrpObj J₂] [IsCommMonObj J₂]
    (e : J₂ ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K')))).obj J₁)
    [IsMonHom e.hom] (τ₀ : (baseChangeFun Fb R).obj B ⟶ J₁) [IsMonHom τ₀]
    (hG : ∃ G : Finset (Sections J₁), ∀ s : Sections J₁, ∃ a : constPts B Fb,
      ∃ g ∈ Subgroup.closure (G : Set _),
        PtsAt.ofSection J₁ (baseChangeHom (k := Fb) (A := R) Fb) s =
          traceAt B J₁ τ₀ a * PtsAt.ofSection J₁ (baseChangeHom (k := Fb) (A := R) Fb) g)
    (τ : (baseChangeFun Fb K').obj B ⟶ J₂) [IsMonHom τ]
    (hτ' : τ = gresτ (Spec.map (CommRingCat.ofHom (algebraMap R K'))) (specStruct Fb R)
      (specStruct Fb K') (specK_comp Fb K' R) e τ₀) :
    AddGroup.FG (Pts J₂ K' ⧸ (trF τ).range) := by
  classical
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing Fb R
  haveI hN : IsNormalRing R := Algebra.isNormalRing_of_smooth (R := Fb) (S := R)
    (IsNormalRing.of_isIntegrallyClosed Fb)
  haveI : IsIntegrallyClosed R := hN.isIntegrallyClosed
  obtain ⟨G, hG⟩ := hG
  let ι := algebraMap R K'
  let π := piEquiv e
  let σm : Sections J₁ →* (ptsOver K' K' ⟶ J₂) :=
    (π.symm : PtsAt J₁ ι →* _).comp (PtsAt.ofSection J₁ ι)
  let f : Additive (Sections J₁) →+ Pts J₂ K' ⧸ (trF τ).range :=
    (QuotientAddGroup.mk' (trF τ).range).comp (MonoidHom.toAdditive σm)
  rw [AddGroup.fg_iff]
  refine ⟨(fun g => f (Additive.ofMul g)) '' (G : Set _), ?_, G.finite_toSet.image _⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨s, hs⟩ := ofSection_surjective R K' J₁ (π (Additive.toMul y))
  obtain ⟨a, g, hg, heq⟩ := hG s
  have h2 := congrArg (PtsAt.map J₁ (mulHom Fb K' R).toRingHom mulHom_comp_baseChangeHom) heq
  rw [map_mul, PtsAt.map_ofSection, PtsAt.map_ofSection] at h2
  have hy : Additive.toMul y = Additive.toMul (trF τ (Additive.ofMul a)) * σm g := by
    have h3 : Additive.toMul y = π.symm (PtsAt.ofSection J₁ ι s) := by
      rw [hs]; exact (π.symm_apply_apply _).symm
    rw [h3, h2, map_mul]
    congr 1
    rw [MulEquiv.symm_apply_eq]
    exact (piEquiv_trF e τ₀ τ hτ' (Additive.ofMul a)).symm
  have hq : (QuotientAddGroup.mk y : Pts J₂ K' ⧸ (trF τ).range) = f (Additive.ofMul g) := by
    have : y = trF τ (Additive.ofMul a) + MonoidHom.toAdditive σm (Additive.ofMul g) :=
      Additive.toMul.injective hy
    rw [this, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).2 (AddMonoidHom.mem_range.2 ⟨_, rfl⟩), zero_add]
    rfl
  rw [hq]
  have hclos : ∀ g' ∈ Subgroup.closure (G : Set (Sections J₁)),
      f (Additive.ofMul g') ∈ AddSubgroup.closure
        ((fun g => f (Additive.ofMul g)) '' (G : Set _)) := by
    intro g' hg'
    refine Subgroup.closure_induction (p := fun g' _ => f (Additive.ofMul g') ∈
      AddSubgroup.closure ((fun g => f (Additive.ofMul g)) '' (G : Set _))) ?_ ?_ ?_ ?_ hg'
    · intro x hx
      exact AddSubgroup.subset_closure ⟨x, hx, rfl⟩
    · simp
    · intro x y _ _ hx hy
      simpa using add_mem hx hy
    · intro x _ hx
      simpa using neg_mem hx
  exact hclos g hg

end Main

end KLOS.Descent.E123

end
