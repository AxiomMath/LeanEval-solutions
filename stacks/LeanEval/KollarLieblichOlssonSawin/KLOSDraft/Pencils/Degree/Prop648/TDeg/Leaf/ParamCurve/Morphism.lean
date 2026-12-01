module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.Map
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.Spread
public import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.Residue
public import StacksFrontier.AlgebraicGeometry.FibreDimension.AffineNoetherianCase

set_option maxSynthPendingDepth 3

/-!
# The rational map `X ⇢ Γ` is a morphism on `X \\ B`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pencil.ParamCurve

open KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f]

variable {F : PencilField f} (M : Model f F)

/-- The morphism `Spec K(X) → Γ` defined by `ι : K(Γ) → K(X)`. -/
def phiZero : Spec X.functionField ⟶ M.Γ :=
  Spec.map (CommRingCat.ofHom M.ιRing) ≫ M.Γ.fromSpecStalk (genericPoint M.Γ)

theorem phiZero_comp : phiZero M ≫ M.gΓ = X.fromSpecStalk (genericPoint X) ≫ f := by
  letI := KLOS.functionFieldAlgebra f
  letI := KLOS.functionFieldAlgebra M.gΓ
  unfold phiZero
  rw [Category.assoc, Stacks.BombieriStepanov.fromSpecStalk_comp_eq_specMap_fieldToStalk M.gΓ,
    Stacks.BombieriStepanov.fromSpecStalk_comp_eq_specMap_fieldToStalk f]
  have hring : fieldToStalk M.gΓ (genericPoint M.Γ) ≫ CommRingCat.ofHom M.ιRing =
      fieldToStalk f (genericPoint X) := by
    ext c
    exact M.ι.commutes c
  exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map hring)

/-- If `ι 𝒪_{Γ,s} = F ∩ 𝒪_{X,x}` then `ι` induces a ring map `𝒪_{Γ,s} → 𝒪_{X,x}`. -/
theorem exists_stalkHom {x : X} {s : M.Γ} (h : placeRing f M s = pRing f F x) :
    ∃ ρ : M.Γ.presheaf.stalk s ⟶ X.presheaf.stalk x,
      ∀ a, algebraMap (X.presheaf.stalk x) X.functionField (ρ.hom a) =
        M.ιRing (algebraMap (M.Γ.presheaf.stalk s) M.Γ.functionField a) := by
  letI := KLOS.functionFieldAlgebra f
  let φ : M.Γ.presheaf.stalk s →+* X.functionField :=
    M.ιRing.comp (algebraMap (M.Γ.presheaf.stalk s) M.Γ.functionField)
  have hφ : ∀ a, φ a ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := fun a => by
    have : φ a ∈ placeRing f M s := ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [h] at this
    exact this.2
  let e : X.presheaf.stalk x ≃+* (algebraMap (X.presheaf.stalk x) X.functionField).range :=
    RingEquiv.ofBijective (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
      ⟨fun a b hab => IsFractionRing.injective (X.presheaf.stalk x) X.functionField
        (congrArg Subtype.val hab), RingHom.rangeRestrict_surjective _⟩
  refine ⟨CommRingCat.ofHom (e.symm.toRingHom.comp (φ.codRestrict _ hφ)), fun a => ?_⟩
  show algebraMap (X.presheaf.stalk x) X.functionField (e.symm (⟨φ a, hφ a⟩)) = φ a
  have := e.apply_symm_apply ⟨φ a, hφ a⟩
  exact congrArg Subtype.val this

/-- `Spec 𝒪_{X,x} → Γ` induced by a ring map `ρ : 𝒪_{Γ,s} → 𝒪_{X,x}`. -/
def psi {x : X} {s : M.Γ} (ρ : M.Γ.presheaf.stalk s ⟶ X.presheaf.stalk x) :
    Spec (X.presheaf.stalk x) ⟶ M.Γ :=
  Spec.map ρ ≫ M.Γ.fromSpecStalk s

theorem psi_comp {x : X} {s : M.Γ} (ρ : M.Γ.presheaf.stalk s ⟶ X.presheaf.stalk x)
    (hρ : ∀ a, algebraMap (X.presheaf.stalk x) X.functionField (ρ.hom a) =
      M.ιRing (algebraMap (M.Γ.presheaf.stalk s) M.Γ.functionField a)) :
    psi M ρ ≫ M.gΓ = X.fromSpecStalk x ≫ f := by
  letI := KLOS.functionFieldAlgebra f
  letI := KLOS.functionFieldAlgebra M.gΓ
  unfold psi
  rw [Category.assoc, Stacks.BombieriStepanov.fromSpecStalk_comp_eq_specMap_fieldToStalk M.gΓ,
    Stacks.BombieriStepanov.fromSpecStalk_comp_eq_specMap_fieldToStalk f]
  have hring : fieldToStalk M.gΓ s ≫ ρ = fieldToStalk f x := by
    ext c
    apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
    have h1 := Stacks.BombieriStepanov.algebraMap_functionFieldAlgebra M.gΓ s c
    have h2 := Stacks.BombieriStepanov.algebraMap_functionFieldAlgebra f x c
    show algebraMap (X.presheaf.stalk x) X.functionField (ρ.hom ((fieldToStalk M.gΓ s).hom c)) =
      algebraMap (X.presheaf.stalk x) X.functionField ((fieldToStalk f x).hom c)
    rw [hρ, ← h1, ← h2]
    exact M.ι.commutes c
  exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map hring)

theorem psi_generic {x : X} {s : M.Γ} (ρ : M.Γ.presheaf.stalk s ⟶ X.presheaf.stalk x)
    (hρ : ∀ a, algebraMap (X.presheaf.stalk x) X.functionField (ρ.hom a) =
      M.ιRing (algebraMap (M.Γ.presheaf.stalk s) M.Γ.functionField a)) :
    Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ psi M ρ = phiZero M := by
  unfold psi phiZero
  have hring : M.Γ.presheaf.stalkSpecializes (genericPoint_specializes s) ≫
      CommRingCat.ofHom M.ιRing =
      ρ ≫ X.presheaf.stalkSpecializes (genericPoint_specializes x) := by
    ext a
    exact (hρ a).symm
  have e1 : Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ Spec.map ρ =
      Spec.map (CommRingCat.ofHom M.ιRing) ≫
        Spec.map (M.Γ.presheaf.stalkSpecializes (genericPoint_specializes s)) :=
    (Spec.map_comp _ _).symm.trans ((congrArg Spec.map hring.symm).trans (Spec.map_comp _ _))
  rw [← Category.assoc, e1, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes s)]
  rfl

variable (hX : NPVar X k f) (hF : F.IsPencil f)

include hX hF in
/-- The ring map `ρ` is local when `ι 𝒪_{Γ,s} = F ∩ 𝒪_{X,x}` exactly. -/
theorem stalkHom_isLocalHom {x : X} {s : M.Γ} (h : placeRing f M s = pRing f F x)
    (ρ : M.Γ.presheaf.stalk s ⟶ X.presheaf.stalk x)
    (hρ : ∀ a, algebraMap (X.presheaf.stalk x) X.functionField (ρ.hom a) =
      M.ιRing (algebraMap (M.Γ.presheaf.stalk s) M.Γ.functionField a)) :
    IsLocalHom ρ.hom := by
  letI := KLOS.functionFieldAlgebra f
  refine ⟨fun a ha => ?_⟩
  obtain ⟨u, hu⟩ := ha.exists_right_inv
  set b := M.ιRing (algebraMap (M.Γ.presheaf.stalk s) M.Γ.functionField a) with hb
  have hb' : algebraMap (X.presheaf.stalk x) X.functionField (ρ.hom a) = b := hρ a
  have hub : algebraMap (X.presheaf.stalk x) X.functionField u * b = 1 := by
    rw [← hb', ← map_mul, mul_comm, hu, map_one]
  have hbF : b ∈ (F.toSubalgebra) := M.ιRing_mem _
  have hb0 : b ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hub; exact zero_ne_one hub
  have hinvF : b⁻¹ ∈ F := F.inv_mem hbF
  have hbinv : b⁻¹ = algebraMap (X.presheaf.stalk x) X.functionField u := by
    exact (eq_inv_of_mul_eq_one_left hub).symm
  have hmem : b⁻¹ ∈ pRing f F x := ⟨hinvF, ⟨u, hbinv.symm⟩⟩
  rw [← h] at hmem
  obtain ⟨c, ⟨a', rfl⟩, hc⟩ := hmem
  have hmul : M.ιRing (algebraMap (M.Γ.presheaf.stalk s) M.Γ.functionField (a * a')) = 1 := by
    rw [map_mul, map_mul, hc]
    exact mul_inv_cancel₀ hb0
  have : a * a' = 1 := by
    apply IsFractionRing.injective (M.Γ.presheaf.stalk s) M.Γ.functionField
    apply M.ιRing.injective
    rw [hmul, map_one, map_one]
  exact IsUnit.of_mul_eq_one a' this

include hX hF in
theorem genericPoint_mem_Uopen : genericPoint X ∈ Uopen hX F hF := by
  show genericPoint X ∉ pBase f F
  rw [mem_pBase_iff hX F hF]
  intro hA
  obtain ⟨t, htF, htt⟩ := exists_transcendental_mem F hF
  exact htt (hA t ⟨htF, Pencils.mem_Ox_generic t⟩)

include hX hF in
theorem exists_morphism_off_base : ∃ g : (Uopen hX F hF).toScheme ⟶ M.Γ, IsExtension hX hF M g := by
  haveI : LocallyOfFiniteType M.gΓ := inferInstance
  haveI : M.Γ.IsSeparated := by
    have : IsSeparated (Limits.terminal.from M.Γ) := by
      rw [show Limits.terminal.from M.Γ = M.gΓ ≫ Limits.terminal.from (Spec (CommRingCat.of k)) from
        Limits.terminal.hom_ext _ _]
      infer_instance
    exact ⟨this⟩
  haveI : (Spec (CommRingCat.of k)).IsSeparated := inferInstance
  have h0 := phiZero_comp M
  have hpt : ∀ x : X, x ∈ Uopen hX F hF → ∃ s : M.Γ, ∃ ρ : M.Γ.presheaf.stalk s ⟶ X.presheaf.stalk x,
      placeRing f M s = pRing f F x ∧
      (∀ a, algebraMap (X.presheaf.stalk x) X.functionField (ρ.hom a) =
        M.ιRing (algebraMap (M.Γ.presheaf.stalk s) M.Γ.functionField a)) ∧ IsLocalHom ρ.hom := by
    intro x hx
    obtain ⟨s, hs⟩ := exists_placeRing_eq hX hF M hx
    obtain ⟨ρ, hρ⟩ := exists_stalkHom M hs
    exact ⟨s, ρ, hs, hρ, stalkHom_isLocalHom M hX hF hs ρ hρ⟩
  have hdom : Uopen hX F hF ≤ (Scheme.RationalMap.ofFunctionField f M.gΓ (phiZero M) h0).domain := by
    intro x hx
    obtain ⟨s, ρ, hs, hρ, -⟩ := hpt x hx
    exact mem_domain_ofFunctionField f M.gΓ (phiZero M) h0 (psi M ρ) (psi_comp M ρ hρ)
      (psi_generic M ρ hρ)
  obtain ⟨g, hg1, hg2⟩ := exists_morphism_of_le_domain f M.gΓ (phiZero M) h0 (Uopen hX F hF) hdom
  have hη : genericPoint X ∈ Uopen hX F hF := by
    show genericPoint X ∉ pBase f F
    rw [mem_pBase_iff hX F hF]
    intro hA
    obtain ⟨t, htF, htt⟩ := exists_transcendental_mem F hF
    exact htt (hA t ⟨htF, Pencils.mem_Ox_generic t⟩)
  have hg2' := hg2 hη
  have key : ∀ (x : X) (hx : x ∈ Uopen hX F hF) (s : M.Γ)
      (ρ : M.Γ.presheaf.stalk s ⟶ X.presheaf.stalk x)
      (hρ : ∀ a, algebraMap (X.presheaf.stalk x) X.functionField (ρ.hom a) =
        M.ιRing (algebraMap (M.Γ.presheaf.stalk s) M.Γ.functionField a)),
      (Uopen hX F hF).fromSpecStalkOfMem x hx ≫ g = psi M ρ := by
    intro x hx s ρ hρ
    haveI : IsDominant (Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x))) := by
      have : IsDominant (Spec.map (CommRingCat.ofHom
          (algebraMap (X.presheaf.stalk x) X.functionField))) :=
        isDominant_specMap_algebraMap _ _
      exact this
    refine ext_of_isDominant_of_isSeparated M.gΓ ?_
      (Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x))) ?_
    · rw [Category.assoc, hg1, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
        psi_comp M ρ hρ]
    · rw [← Category.assoc, opens_fromSpecStalkOfMem_specializes _ hx hη, hg2',
        psi_generic M ρ hρ]
  have hgs : ∀ (x : X) (hx : x ∈ Uopen hX F hF) (s : M.Γ)
      (ρ : M.Γ.presheaf.stalk s ⟶ X.presheaf.stalk x)
      (hρ : ∀ a, algebraMap (X.presheaf.stalk x) X.functionField (ρ.hom a) =
        M.ιRing (algebraMap (M.Γ.presheaf.stalk s) M.Γ.functionField a)),
      IsLocalHom ρ.hom → g ⟨x, hx⟩ = s := by
    intro x hx s ρ hρ hloc
    let cp : Spec (X.presheaf.stalk x) := IsLocalRing.closedPoint (X.presheaf.stalk x)
    have h1 := congrArg (fun φ => φ cp) (key x hx s ρ hρ)
    simp only [Scheme.Hom.comp_apply] at h1
    have hcp : (Uopen hX F hF).fromSpecStalkOfMem x hx cp = ⟨x, hx⟩ := by
      apply Subtype.ext
      show (Uopen hX F hF).ι ((Uopen hX F hF).fromSpecStalkOfMem x hx cp) = x
      rw [← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_ι,
        Scheme.fromSpecStalk_closedPoint]
    rw [hcp] at h1
    rw [h1]
    unfold psi
    rw [Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  refine ⟨g, hg1, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨s, ρ, hs, hρ, hloc⟩ := hpt x hx
    rw [hgs x hx s ρ hρ hloc]
    exact hs
  · intro w
    obtain ⟨s, ρ, hs, hρ, hloc⟩ := hpt ((Uopen hX F hF).ι w) w.2
    have hgsw : g w = s := (congrArg g (Subtype.ext rfl)).trans
      (hgs ((Uopen hX F hF).ι w) w.2 s ρ hρ hloc)
    subst hgsw
    exact ⟨ρ, hρ, fun hx => key ((Uopen hX F hF).ι w) hx _ ρ hρ⟩

end KLOS.Pencil.ParamCurve

end
