module

public import StacksFrontier.AlgebraicGeometry.ModuleLimits.FGSubalgebraBaseChangeSupplement
public import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.RigidifiedPicardDegree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.JacobianBridgePicLimit
public import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.CohomologyOpenSubfunctor
public import StacksFrontier.AlgebraicGeometry.Picard.RelativeCurveDegreeLocallyConstant

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.Adequate
  Stacks.FGSubalgebraLimit

universe u

namespace KLOS.MordellWeil.Jacobian.Bridge.Spread

variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]

/-- **Hom side**: a morphism from `Spec R` to a scheme locally of finite presentation over `k`
factors through `Spec A` for a finitely generated `k`-subalgebra `A ⊆ R`. -/
theorem hom_spread (J : Over (Spec (.of k))) [LocallyOfFinitePresentation J.hom]
    (a : (specLimitCone k R).cone.pt ⟶ J) :
    ∃ (A : (FgSubalgebras k R)ᵒᵖ) (g : (specDiagram k R).obj A ⟶ J),
      (specLimitCone k R).cone.π.app A ≫ g = a := by
  have hc : IsLimit ((Over.forget _).mapCone (specLimitCone k R).cone) :=
    isLimitOfPreserves _ (specLimitCone k R).isLimit
  have : ∀ {i j : (FgSubalgebras k R)ᵒᵖ} (f : i ⟶ j),
      IsAffineHom ((specDiagram k R ⋙ Over.forget _).map f) := fun f => by
    change IsAffineHom (Spec.map _)
    infer_instance
  have : ∀ i : (FgSubalgebras k R)ᵒᵖ, CompactSpace ((specDiagram k R ⋙ Over.forget _).obj i) :=
    fun i => by
      change CompactSpace (Spec _)
      infer_instance
  have : ∀ i : (FgSubalgebras k R)ᵒᵖ,
      QuasiSeparatedSpace ((specDiagram k R ⋙ Over.forget _).obj i) := fun i => by
    change QuasiSeparatedSpace (Spec _)
    infer_instance
  obtain ⟨i, g, hg1, hg2⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation (S := Spec (.of k)) (X := J.left)
    (specDiagram k R ⋙ Over.forget _)
    { app := fun i => ((specDiagram k R).obj i).hom
      naturality := fun i j f => by
        simp only [Functor.const_obj_map, Category.comp_id]
        exact Over.w ((specDiagram k R).map f) }
    J.hom ((Over.forget _).mapCone (specLimitCone k R).cone) hc a.left (by
      ext i
      exact (Over.w ((specLimitCone k R).cone.π.app i)).trans (Over.w a).symm)
  exact ⟨i, Over.homMk g hg2, by ext; simpa using hg1⟩

/-- **Assembly** (formal diagram chase).  Let `c` be a cofiltered limit cone of `D` in `Over S`,
`G` a presheaf of groups and `φ_T : Hom(T, J) → G(T)` natural in `T`.  If `Hom(-, J)` has the
"spreading" property for `c` (`h1`, `J` locally of finite presentation), `G` is "continuous" for
`c` (`h3`, `h4`), and `φ` is bijective at each stage, then `φ` is bijective at `c.pt`. -/
theorem bijective_of_spread {S : Scheme.{u}} {I : Type*} [Category I] [IsCofiltered I]
    (D : I ⥤ Over S) (c : Cone D) (J : Over S) (G : (Over S)ᵒᵖ ⥤ GrpCat.{u})
    (φ : ∀ T : Over S, (T ⟶ J) → G.obj (op T))
    (hnat : ∀ {T T' : Over S} (g : T ⟶ T') (a : T' ⟶ J), φ T (g ≫ a) = G.map g.op (φ T' a))
    (h1 : ∀ a : c.pt ⟶ J, ∃ (i : I) (g : D.obj i ⟶ J), c.π.app i ≫ g = a)
    (h3 : ∀ x : G.obj (op c.pt),
      ∃ (i : I) (y : G.obj (op (D.obj i))), G.map (c.π.app i).op y = x)
    (h4 : ∀ (i : I) (y : G.obj (op (D.obj i))), G.map (c.π.app i).op y = 1 →
      ∃ (j : I) (e : j ⟶ i), G.map (D.map e).op y = 1)
    (h5 : ∀ i : I, Function.Bijective (φ (D.obj i))) :
    Function.Bijective (φ c.pt) := by
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · obtain ⟨i, a', rfl⟩ := h1 a
    obtain ⟨j, b', rfl⟩ := h1 b
    obtain ⟨k, u, v, -⟩ := IsCofilteredOrEmpty.cone_objs i j
    have hu : c.π.app k ≫ D.map u = c.π.app i := c.w u
    have hv : c.π.app k ≫ D.map v = c.π.app j := c.w v
    have ea : c.π.app i ≫ a' = c.π.app k ≫ (D.map u ≫ a') := by rw [← Category.assoc, hu]
    have eb : c.π.app j ≫ b' = c.π.app k ≫ (D.map v ≫ b') := by rw [← Category.assoc, hv]
    rw [ea, eb] at hab ⊢
    generalize D.map u ≫ a' = a'' at hab ⊢
    generalize D.map v ≫ b' = b'' at hab ⊢
    rw [hnat, hnat] at hab
    have hy : G.map (c.π.app k).op (φ _ a'' * (φ _ b'')⁻¹) = 1 := by
      rw [map_mul, map_inv, hab, mul_inv_cancel]
    obtain ⟨l, e, he⟩ := h4 k _ hy
    rw [map_mul, map_inv, mul_inv_eq_one, ← hnat, ← hnat] at he
    have := (h5 l).1 he
    rw [← c.w e, Category.assoc, Category.assoc, this]
  · obtain ⟨i, y, rfl⟩ := h3 x
    obtain ⟨a, rfl⟩ := (h5 i).2 y
    exact ⟨c.π.app i ≫ a, hnat _ _⟩


section Affine

variable {L : Type u} [Field L] (T : Over (Spec (.of L))) [IsAffine T.left]

/-- The ring of global sections of an affine `L`-scheme, as an `L`-algebra. -/
@[instance_reducible] def affAlgebra : Algebra L Γ(T.left, ⊤) :=
  (CommRingCat.Hom.hom (T.hom.appTop)).comp
    (CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of L)).inv) |>.toAlgebra

attribute [local instance] affAlgebra

theorem affAlgebra_cone_pt :
    (specLimitCone L Γ(T.left, ⊤)).cone.pt =
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L Γ(T.left, ⊤)))) := by
  rfl

theorem isoSpec_comp : T.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L Γ(T.left, ⊤))) = T.hom := by
  have := Scheme.isoSpec_hom_naturality T.hom
  have h2 : (Spec (CommRingCat.of L)).isoSpec.hom ≫ Spec.map (Scheme.ΓSpecIso (.of L)).inv = 𝟙 _ := by
    simp [Scheme.isoSpec]
  have h3 : Spec.map (CommRingCat.ofHom (algebraMap L Γ(T.left, ⊤))) =
      Spec.map (Scheme.Hom.appTop T.hom) ≫ Spec.map (Scheme.ΓSpecIso (.of L)).inv := by
    rw [← Spec.map_comp]; rfl
  rw [h3, ← Category.assoc, this, Category.assoc, h2, Category.comp_id]

theorem exists_iso_cone_pt :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra L R),
      Nonempty (T ≅ (specLimitCone L R).cone.pt) :=
  ⟨Γ(T.left, ⊤), inferInstance, affAlgebra T, ⟨Over.isoMk T.left.isoSpec (isoSpec_comp T)⟩⟩

end Affine

/-! ### The base-change tower -/

section BC

open Stacks.RigidifiedPicard

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (R : Type u) [CommRing R] [Algebra k R]

/-- `bcFunctor f` is `Over.pullback f` up to the symmetry of the fibre product. -/
def bcIso : bcFunctor f ≅ Over.pullback f ⋙ Over.forget X :=
  NatIso.ofComponents (fun T => pullbackSymmetry f T.hom) (by
    intro T U g
    apply pullback.hom_ext
    · change (bcMap f g ≫ (pullbackSymmetry f U.hom).hom) ≫ pullback.fst U.hom f =
        ((pullbackSymmetry f T.hom).hom ≫ pullback.lift (pullback.fst T.hom f ≫ g.left)
          (pullback.snd T.hom f) _) ≫ pullback.fst U.hom f
      rw [Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_fst,
        pullbackSymmetry_hom_comp_fst_assoc, bcMap_snd]
    · change (bcMap f g ≫ (pullbackSymmetry f U.hom).hom) ≫ pullback.snd U.hom f =
        ((pullbackSymmetry f T.hom).hom ≫ pullback.lift (pullback.fst T.hom f ≫ g.left)
          (pullback.snd T.hom f) _) ≫ pullback.snd U.hom f
      rw [Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_snd,
        pullbackSymmetry_hom_comp_snd, bcMap_fst])

instance : PreservesLimitsOfShape (FgSubalgebras k R)ᵒᵖ (bcFunctor f) :=
  preservesLimitsOfShape_of_natIso (bcIso f).symm

/-- The base-change tower `A ↦ C_A` and its limit cone `C_R`. -/
abbrev bcTower : (FgSubalgebras k R)ᵒᵖ ⥤ Scheme.{u} := specDiagram k R ⋙ bcFunctor f

/-- The base-change cone over `bcTower f R`: the image of the limit cone `Spec R → Spec A` under base change along `f`. -/
abbrev bcCone : Cone (bcTower f R) := (bcFunctor f).mapCone (specLimitCone k R).cone

/-- The base-change cone `bcCone f R` is a limit cone, since base change along `f` preserves this limit. -/
def bcConeIsLimit : IsLimit (bcCone f R) :=
  isLimitOfPreserves (bcFunctor f) (specLimitCone k R).isLimit

instance bcTower_isAffineHom {i j : (FgSubalgebras k R)ᵒᵖ} (g : i ⟶ j) :
    IsAffineHom ((bcTower f R).map g) := by
  have hg : IsAffineHom ((specDiagram k R).map g).left := by
    change IsAffineHom (Spec.map _); infer_instance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (bcMap_isPullback_proj f ((specDiagram k R).map g)).flip hg

theorem isAffineHom_bcFst (i : (FgSubalgebras k R)ᵒᵖ) :
    IsAffineHom (pullback.fst f ((specDiagram k R).obj i).hom) := by
  have hg : IsAffineHom ((specDiagram k R).obj i).hom := by
    change IsAffineHom (Spec.map _); infer_instance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback f ((specDiagram k R).obj i).hom).flip hg

variable [IsProper f]

include f in
theorem compactSpace_of_isProper : CompactSpace X :=
  (quasiCompact_iff_compactSpace f).1 inferInstance

include f in
theorem quasiSeparatedSpace_of_isProper : QuasiSeparatedSpace X :=
  @quasiSeparatedSpace_of_quasiSeparated _ _ f inferInstance inferInstance

theorem compactSpace_bcTower (i : (FgSubalgebras k R)ᵒᵖ) :
    CompactSpace ((bcTower f R).obj i) := by
  haveI := compactSpace_of_isProper f
  haveI := isAffineHom_bcFst f R i
  exact ⟨QuasiCompact.isCompact_preimage (f := pullback.fst f ((specDiagram k R).obj i).hom)
    _ isOpen_univ isCompact_univ⟩

theorem quasiSeparatedSpace_bcTower (i : (FgSubalgebras k R)ᵒᵖ) :
    QuasiSeparatedSpace ((bcTower f R).obj i) := by
  haveI := quasiSeparatedSpace_of_isProper f
  haveI := isAffineHom_bcFst f R i
  have hsep : IsSeparated (pullback.fst f ((specDiagram k R).obj i).hom) :=
    IsSeparated.of_isAffineHom _
  have hq : QuasiSeparated (pullback.fst f ((specDiagram k R).obj i).hom) := inferInstance
  exact @quasiSeparatedSpace_of_quasiSeparated _ _ (pullback.fst f ((specDiagram k R).obj i).hom)
    inferInstance hq

end BC

/-! ### The Picard side -/

section Pic

open Stacks.RigidifiedPicard

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [LocallyOfFiniteType f] [Flat f] [LocallyOfFinitePresentation f]
  (hdim : ∀ s, topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) (R : Type u) [CommRing R] [Algebra k R]

theorem denseRange_leg (A : (FgSubalgebras k R)ᵒᵖ) :
    DenseRange ((specLimitCone k R).cone.π.app A).left := by
  have h := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
    (Subalgebra.val A.unop.1).toRingHom).2 (by
    intro x hx
    have : x = 0 := Subtype.val_injective (by simpa using hx)
    simp [this])
  change DenseRange (Spec.map (CommRingCat.ofHom (Subalgebra.val A.unop.1).toRingHom))
  exact DenseRange.of_comp h

/-- **Pic side, surjectivity**: every rigidified degree-zero class on `C_R` comes from
`C_A` for some finitely generated `k`-subalgebra `A ⊆ R`. -/
theorem pic_spread_surj
    (x : (functorZero f hdim σ hσ).obj (op (specLimitCone k R).cone.pt)) :
    ∃ (A : (FgSubalgebras k R)ᵒᵖ)
      (y : (functorZero f hdim σ hσ).obj (op ((specDiagram k R).obj A))),
      (functorZero f hdim σ hσ).map ((specLimitCone k R).cone.π.app A).op y = x := by
  haveI := compactSpace_of_isProper f
  haveI := quasiSeparatedSpace_of_isProper f
  haveI := compactSpace_bcTower f R
  haveI := quasiSeparatedSpace_bcTower f R
  let T := (specLimitCone k R).cone.pt
  obtain ⟨A, y0, hy0⟩ := PicLimit.picard_spread_surj (bcTower f R) (bcCone f R)
    (bcConeIsLimit f R)
    (smallEquiv (bc f T) ((Multiplicative.toAdd x : groupZero f hdim σ hσ T) :
      group f σ hσ T))
  let TA := (specDiagram k R).obj A
  let π : T ⟶ TA := (specLimitCone k R).cone.π.app A
  have hy0' : Stacks.Picard.schemePullbackClass (bcMap f π) y0 =
      smallEquiv (bc f T) ((Multiplicative.toAdd x : groupZero f hdim σ hσ T) : group f σ hσ T) :=
    hy0
  have hxrig : Stacks.Picard.schemePullbackClass (bcSection f σ hσ T)
      (smallEquiv (bc f T) ((Multiplicative.toAdd x : groupZero f hdim σ hσ T) : group f σ hσ T))
        = 0 :=
    (mem_group_iff f σ hσ T _).1 (Multiplicative.toAdd x : groupZero f hdim σ hσ T).1.2
  let y0' : Stacks.Picard.ofScheme (bc f TA) := y0
  let y1 : Stacks.Picard.ofScheme (bc f TA) := y0' -
    Stacks.Picard.schemePullbackClass (bcProj f TA)
      (Stacks.Picard.schemePullbackClass (bcSection f σ hσ TA) y0')
  have h1 : Stacks.Picard.schemePullbackClass (bcSection f σ hσ TA) y1 = 0 := by
    have : Stacks.Picard.schemePullbackClass (bcSection f σ hσ TA) y1 =
        Stacks.Picard.schemePullbackClass (bcSection f σ hσ TA) y0' -
        Stacks.Picard.schemePullbackClass (bcSection f σ hσ TA)
          (Stacks.Picard.schemePullbackClass (bcProj f TA)
            (Stacks.Picard.schemePullbackClass (bcSection f σ hσ TA) y0')) :=
      map_sub (Stacks.Picard.schemePullbackClassHom (bcSection f σ hσ TA)) _ _
    rw [this, schemePullbackClass_bcSection_bcProj, sub_self]
  have h2 : Stacks.Picard.schemePullbackClass (bcMap f π) y1 =
      smallEquiv (bc f T) ((Multiplicative.toAdd x : groupZero f hdim σ hσ T) : group f σ hσ T) := by
    have : Stacks.Picard.schemePullbackClass (bcMap f π) y1 =
        Stacks.Picard.schemePullbackClass (bcMap f π) y0' -
        Stacks.Picard.schemePullbackClass (bcMap f π)
          (Stacks.Picard.schemePullbackClass (bcProj f TA)
            (Stacks.Picard.schemePullbackClass (bcSection f σ hσ TA) y0')) :=
      map_sub (Stacks.Picard.schemePullbackClassHom (bcMap f π)) _ _
    rw [this, hy0']
    have hZ : Stacks.Picard.schemePullbackClass (bcMap f π)
        (Stacks.Picard.schemePullbackClass (bcProj f TA)
          (Stacks.Picard.schemePullbackClass (bcSection f σ hσ TA) y0')) = 0 := by
      set w := Stacks.Picard.schemePullbackClass (bcSection f σ hσ TA) y0' with hw
      have e1 := Stacks.Picard.schemePullbackClass_comp (bcMap f π) (bcProj f TA) w
      have e2 := Stacks.Picard.schemePullbackClass_comp (bcProj f T) π.left w
      have e3 := Stacks.Picard.schemePullbackClass_comp π.left (bcSection f σ hσ TA) y0'
      have e4 := Stacks.Picard.schemePullbackClass_comp (bcSection f σ hσ T) (bcMap f π) y0'
      rw [bcMap_snd] at e1
      rw [e1, ← e2, hw, e3, ← bcSection_comp_bcMap f σ hσ π, ← e4, hy0', hxrig]
      exact map_zero (Stacks.Picard.schemePullbackClassHom (bcProj f T))
    rw [hZ, sub_zero]
  let xs : groupZero f hdim σ hσ T := Multiplicative.toAdd x
  let y1s : Stacks.Picard.smallOfScheme (bc f TA) := (smallEquiv (bc f TA)).symm y1
  have hy1s : smallEquiv (bc f TA) y1s = y1 := (smallEquiv (bc f TA)).apply_symm_apply y1
  have hmem : y1s ∈ group f σ hσ TA := (mem_group_iff f σ hσ TA _).2 (by rw [hy1s]; exact h1)
  have hpull : Stacks.Picard.smallSchemePullbackClassHom (bcMap f π) y1s =
      ((xs : group f σ hσ T) : Stacks.Picard.smallOfScheme (bc f T)) := by
    apply (smallEquiv (bc f T)).injective
    rw [smallEquiv_smallSchemePullbackClassHom, hy1s]
    exact h2
  have hlc := isLocallyConstant_relativeInvertibleDegreeHom (bcProj f TA)
    (finitePresentation_bcProj f TA) (topologicalKrullDim_fiber_bcProj_le f hdim TA)
    (smallEquiv (bc f TA) y1s)
  have hz : ∀ s : T.left, degree f hdim TA y1s (π.left s) = 0 := by
    intro s
    have h3 := degree_smallSchemePullbackClassHom_bcMap f hdim π y1s
    rw [hpull] at h3
    have h4 := (mem_groupZero_iff f hdim σ hσ T xs).1 xs.2 s
    have := congrFun h3 s
    simp only [Function.comp_apply] at this
    rw [← this]
    exact h4
  have hdeg : ∀ t : TA.left, degree f hdim TA y1s t = 0 := by
    have hcl : IsClosed {t : TA.left | degree f hdim TA y1s t = 0} := hlc.isClosed_fiber 0
    have hsub : Set.range π.left ⊆ {t : TA.left | degree f hdim TA y1s t = 0} := by
      rintro _ ⟨s, rfl⟩
      exact hz s
    have := closure_minimal hsub hcl
    rw [(denseRange_leg R A).closure_range] at this
    intro t
    exact this (Set.mem_univ t)
  refine ⟨A, Multiplicative.ofAdd ⟨⟨y1s, hmem⟩, (mem_groupZero_iff f hdim σ hσ TA _).2 hdeg⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  apply Subtype.ext
  exact (coe_groupMap f σ hσ π ⟨y1s, hmem⟩).trans hpull

/-- **Pic side, injectivity**: a class on `C_A` that dies on `C_R` already dies on `C_{A'}` for some
finitely generated `A ⊆ A' ⊆ R`. -/
theorem pic_spread_inj (A : (FgSubalgebras k R)ᵒᵖ)
    (y : (functorZero f hdim σ hσ).obj (op ((specDiagram k R).obj A)))
    (h : (functorZero f hdim σ hσ).map ((specLimitCone k R).cone.π.app A).op y = 1) :
    ∃ (B : (FgSubalgebras k R)ᵒᵖ) (e : B ⟶ A),
      (functorZero f hdim σ hσ).map ((specDiagram k R).map e).op y = 1 := by
  haveI := compactSpace_of_isProper f
  haveI := quasiSeparatedSpace_of_isProper f
  haveI := compactSpace_bcTower f R
  haveI := quasiSeparatedSpace_bcTower f R
  let T := (specLimitCone k R).cone.pt
  let TA := (specDiagram k R).obj A
  let π : T ⟶ TA := (specLimitCone k R).cone.π.app A
  let ys : Stacks.Picard.smallOfScheme (bc f TA) :=
    ((Multiplicative.toAdd y : groupZero f hdim σ hσ TA) : group f σ hσ TA)
  have key : ∀ {B : Over (Spec (.of k))} (g : B ⟶ TA),
      (functorZero f hdim σ hσ).map g.op y = 1 ↔
        Stacks.Picard.schemePullbackClass (bcMap f g) (smallEquiv (bc f TA) ys) = 0 := by
    intro B g
    rw [← smallEquiv_smallSchemePullbackClassHom, AddEquiv.map_eq_zero_iff]
    constructor
    · intro hg
      have := congrArg (fun z : (functorZero f hdim σ hσ).obj (op B) =>
        (((Multiplicative.toAdd z : groupZero f hdim σ hσ B) : group f σ hσ B) :
          Stacks.Picard.smallOfScheme (bc f B))) hg
      exact this
    · intro hg
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      apply Subtype.ext
      exact hg
  obtain ⟨B, e, he⟩ := PicLimit.picard_spread_inj (bcTower f R) (bcCone f R) (bcConeIsLimit f R)
    A (smallEquiv (bc f TA) ys) ((key π).1 h)
  exact ⟨B, e, (key _).2 he⟩

end Pic

end KLOS.MordellWeil.Jacobian.Bridge.Spread
end
