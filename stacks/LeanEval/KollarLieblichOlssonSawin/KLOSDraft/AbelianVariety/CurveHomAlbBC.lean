module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardBaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomAlbYoneda
public import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.RigidifiedPicardDegree

set_option maxSynthPendingDepth 3

/-!
# Base change of the rigidified degree-zero Picard functor

For a pullback square `X' = X ×_S S'` (`g : S' ⟶ S`, `σ' = σ_{S'}`), the functor `Pic⁰_{X'/S',σ'}` on
`S'`-schemes is the restriction of `Pic⁰_{X/S,σ}` along `Over.map g`, and a Jacobian `J` over `S`
base changes to a representing object over `S'`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
  CartesianMonoidalCategory Stacks.RigidifiedPicard

universe u

namespace KLOS.AV

section BC

variable {S S' X X' : Scheme.{u}} {g : S' ⟶ S} {f : X ⟶ S} {f' : X' ⟶ S'} {p : X' ⟶ X}
  (hp : IsPullback p f' f g)

/-- `X'_T ≅ X_{T}` for an `S'`-scheme `T`. -/
def bcPaste (T : Over S') : bc f' T ≅ bc f ((Over.map g).obj T) :=
  KLOS.MordellWeil.Jacobian.pasteIso hp T.hom

@[reassoc (attr := simp)]
theorem bcPaste_hom_fst (T : Over S') :
    (bcPaste hp T).hom ≫ pullback.fst f ((Over.map g).obj T).hom = pullback.fst f' T.hom ≫ p :=
  KLOS.MordellWeil.Jacobian.pasteIso_hom_fst hp T.hom

@[reassoc (attr := simp)]
theorem bcPaste_hom_snd (T : Over S') :
    (bcPaste hp T).hom ≫ bcProj f ((Over.map g).obj T) = bcProj f' T :=
  KLOS.MordellWeil.Jacobian.pasteIso_hom_snd hp T.hom

variable (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S) (σ' : S' ⟶ X') (hσ' : σ' ≫ f' = 𝟙 S')
  (hσσ : σ' ≫ p = g ≫ σ)

include hσσ in
theorem bcSection_bcPaste (T : Over S') :
    bcSection f' σ' hσ' T ≫ (bcPaste hp T).hom = bcSection f σ hσ ((Over.map g).obj T) := by
  apply pullback.hom_ext
  · rw [Category.assoc, bcPaste_hom_fst, bcSection_comp_fst_assoc, bcSection_comp_fst,
      Over.map_obj_hom, Category.assoc, ← hσσ]
  · rw [Category.assoc, bcPaste_hom_snd, bcSection_comp_snd, bcSection_comp_snd]
    rfl

theorem bcPaste_naturality {T U : Over S'} (a : T ⟶ U) :
    bcMap f' a ≫ (bcPaste hp U).hom = (bcPaste hp T).hom ≫ bcMap f ((Over.map g).map a) :=
  KLOS.MordellWeil.Jacobian.pasteIso_naturality hp T.hom U.hom a.left (Over.w a)


omit hp in
/-- Restriction of an additive equivalence to subgroups. -/
def subgroupEquiv {A A' : Type*} [AddGroup A] [AddGroup A'] (e : A ≃+ A') (K : AddSubgroup A)
    (K' : AddSubgroup A') (h : ∀ x, x ∈ K ↔ e x ∈ K') : K ≃+ K' where
  toFun x := ⟨e x, (h _).1 x.2⟩
  invFun y := ⟨e.symm y, (h _).2 (by simpa using y.2)⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x y := by ext; simp

omit hp in
@[simp] theorem subgroupEquiv_apply {A A' : Type*} [AddGroup A] [AddGroup A'] (e : A ≃+ A')
    (K : AddSubgroup A) (K' : AddSubgroup A') (h : ∀ x, x ∈ K ↔ e x ∈ K') (x : K) :
    ((subgroupEquiv e K K' h x : K') : A') = e x := rfl

theorem smallPullback_inv_hom {A B : Scheme.{u}} (e : A ≅ B) (x : Stacks.Picard.smallOfScheme B) :
    Stacks.Picard.smallSchemePullbackClassHom e.inv (Stacks.Picard.smallSchemePullbackClassHom e.hom x) =
      x := by
  rw [Stacks.Picard.smallSchemePullbackClassHom_comp, Iso.inv_hom_id,
    Stacks.Picard.smallSchemePullbackClassHom_id]

theorem smallPullback_hom_inv {A B : Scheme.{u}} (e : A ≅ B) (x : Stacks.Picard.smallOfScheme A) :
    Stacks.Picard.smallSchemePullbackClassHom e.hom (Stacks.Picard.smallSchemePullbackClassHom e.inv x) =
      x := by
  rw [Stacks.Picard.smallSchemePullbackClassHom_comp, Iso.hom_inv_id,
    Stacks.Picard.smallSchemePullbackClassHom_id]

/-- Pullback of small Picard classes along an isomorphism of schemes. -/
def smallPullbackEquiv {A B : Scheme.{u}} (e : A ≅ B) :
    Stacks.Picard.smallOfScheme B ≃+ Stacks.Picard.smallOfScheme A where
  toFun x := Stacks.Picard.smallSchemePullbackClassHom e.hom x
  invFun y := Stacks.Picard.smallSchemePullbackClassHom e.inv y
  left_inv x := smallPullback_inv_hom e x
  right_inv y := smallPullback_hom_inv e y
  map_add' x y := map_add _ x y

/-- Pullback of small Picard classes along `bcPaste`. -/
def picIso (T : Over S') :
    Stacks.Picard.smallOfScheme (bc f ((Over.map g).obj T)) ≃+
      Stacks.Picard.smallOfScheme (bc f' T) :=
  smallPullbackEquiv (bcPaste hp T)

theorem picIso_apply (T : Over S') (x) :
    picIso hp T x = Stacks.Picard.smallSchemePullbackClassHom (bcPaste hp T).hom x := rfl

include hσσ in
theorem mem_group_picIso (T : Over S') (x) :
    x ∈ group f σ hσ ((Over.map g).obj T) ↔ picIso hp T x ∈ group f' σ' hσ' T := by
  rw [group, group, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, picIso_apply,
    Stacks.Picard.smallSchemePullbackClassHom_comp, bcSection_bcPaste hp σ hσ σ' hσ' hσσ]

/-- The rigidified Picard groups agree. -/
def groupEquiv (T : Over S') : group f σ hσ ((Over.map g).obj T) ≃+ group f' σ' hσ' T :=
  subgroupEquiv (picIso hp T) _ _ (mem_group_picIso hp σ hσ σ' hσ' hσσ T)

variable [IsProper f] [LocallyOfFiniteType f] [IsProper f'] [LocallyOfFiniteType f']
  (hdim : ∀ s : S, topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (hdim' : ∀ s : S', topologicalKrullDim ↥(f'.fiber s) ≤ 1)

theorem degree_picIso (T : Over S') (x) :
    degree f' hdim' T (picIso hp T x) = degree f hdim ((Over.map g).obj T) x := by
  simp only [degree, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
    picIso_apply, smallEquiv_smallSchemePullbackClassHom]
  have hsq : IsPullback (bcPaste hp T).hom (bcProj f' T) (bcProj f ((Over.map g).obj T))
      (𝟙 T.left) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  rw [relativeInvertibleDegreeHom_schemePullbackClass_of_isPullback hsq
    (topologicalKrullDim_fiber_bcProj_le f hdim _)
    (topologicalKrullDim_fiber_bcProj_le f' hdim' T)]
  rfl

include hσσ in
theorem mem_groupZero_groupEquiv (T : Over S') (x : group f σ hσ ((Over.map g).obj T)) :
    x ∈ groupZero f hdim σ hσ ((Over.map g).obj T) ↔
      groupEquiv hp σ hσ σ' hσ' hσσ T x ∈ groupZero f' hdim' σ' hσ' T := by
  rw [mem_groupZero_iff, mem_groupZero_iff]
  have : ∀ t, degree f' hdim' T ((groupEquiv hp σ hσ σ' hσ' hσσ T x : group f' σ' hσ' T) :
      Stacks.Picard.smallOfScheme (bc f' T)) t =
      degree f hdim ((Over.map g).obj T) (x : Stacks.Picard.smallOfScheme _) t := fun t => by
    rw [groupEquiv, subgroupEquiv_apply, degree_picIso hp hdim hdim']
  simp only [this]
  exact Iff.rfl

/-- The degree-zero rigidified Picard groups agree. -/
def groupZeroEquiv (T : Over S') :
    groupZero f hdim σ hσ ((Over.map g).obj T) ≃+ groupZero f' hdim' σ' hσ' T :=
  subgroupEquiv (groupEquiv hp σ hσ σ' hσ' hσσ T) _ _
    (mem_groupZero_groupEquiv hp σ hσ σ' hσ' hσσ hdim hdim' T)

/-- Componentwise group isomorphism of `functorZeroIso`. -/
def zeroGrpIso (T : Over S') :
    GrpCat.of (Multiplicative (groupZero f hdim σ hσ ((Over.map g).obj T))) ≅
      GrpCat.of (Multiplicative (groupZero f' hdim' σ' hσ' T)) :=
  MulEquiv.toGrpIso
    (X := GrpCat.of (Multiplicative (groupZero f hdim σ hσ ((Over.map g).obj T))))
    (Y := GrpCat.of (Multiplicative (groupZero f' hdim' σ' hσ' T)))
    (AddEquiv.toMultiplicative (groupZeroEquiv hp σ hσ σ' hσ' hσσ hdim hdim' T) :
      Multiplicative (groupZero f hdim σ hσ ((Over.map g).obj T)) ≃*
        Multiplicative (groupZero f' hdim' σ' hσ' T))

/-- `Pic⁰_{X/S,σ}` restricted to `S'`-schemes is `Pic⁰_{X'/S',σ'}`. -/
def functorZeroIso :
    (Over.map g).op ⋙ functorZero f hdim σ hσ ≅ functorZero f' hdim' σ' hσ' :=
  NatIso.ofComponents
    (fun T => zeroGrpIso hp σ hσ σ' hσ' hσσ hdim hdim' T.unop)
    (by
      intro T U a
      refine GrpCat.hom_ext (MonoidHom.ext fun x => ?_)
      refine congrArg Multiplicative.ofAdd (Subtype.ext (Subtype.ext ?_))
      show Stacks.Picard.smallSchemePullbackClassHom (bcPaste hp U.unop).hom
          (Stacks.Picard.smallSchemePullbackClassHom (bcMap f ((Over.map g).map a.unop)) _) =
        Stacks.Picard.smallSchemePullbackClassHom (bcMap f' a.unop)
          (Stacks.Picard.smallSchemePullbackClassHom (bcPaste hp T.unop).hom _)
      rw [Stacks.Picard.smallSchemePullbackClassHom_comp,
        Stacks.Picard.smallSchemePullbackClassHom_comp, bcPaste_naturality hp]
      rfl)

section Jac

variable (J : Grp (Over S)) (e : yonedaGrp.obj J ≅ functorZero f hdim σ hσ)

/-- **Base change of a Jacobian**: if `J` represents `Pic⁰_{X/S,σ}` then `g^* J` represents
`Pic⁰_{X'/S',σ'}`. -/
def jacobianBaseChangeIso :
    yonedaGrp.obj (pullbackGrp g J) ≅ functorZero f' hdim' σ' hσ' :=
  yonedaPullbackIso g J ≪≫ Functor.isoWhiskerLeft (Over.map g).op e ≪≫
    functorZeroIso hp σ hσ σ' hσ' hσσ hdim hdim'

end Jac

end BC

end KLOS.AV

end
