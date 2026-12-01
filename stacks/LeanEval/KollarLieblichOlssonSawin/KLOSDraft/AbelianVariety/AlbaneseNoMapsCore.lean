module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseRigidity
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseTranslBasic

set_option maxSynthPendingDepth 3

/-!
# No non-constant maps `ℙᵐ ⟶ B` over an algebraically closed field (core)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TensorProduct HomogeneousIdeal

universe u

namespace KLOS.AV.Transl

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type u) [Field K] (m : ℕ)

/-- The unique point of `Spec K`. -/
abbrev pt : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K

/-- A point of `ℙᵐ` all of whose homogeneous ideal contains `x₀`, as a `K`-point. -/
theorem exists_pointInfty [IsAlgClosed K] (hm : 1 ≤ m) :
    ∃ x : Spec (CommRingCat.of K) ⟶ X0 K m, x ≫ hX K m = 𝟙 _ ∧
      (MvPolynomial.X 0 : P K m) ∈ (x (pt K)).asHomogeneousIdeal := by
  have : JacobsonSpace ↥(X0 K m) := LocallyOfFiniteType.jacobsonSpace (hX K m)
  let J : HomogeneousIdeal (G K m) :=
    ⟨Ideal.span {(MvPolynomial.X 0 : P K m)}, Ideal.homogeneous_span _ _ (by
      rintro _ rfl
      exact ⟨1, (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X _ _)⟩)⟩
  have hprime : J.toIdeal.IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero _)).2 MvPolynomial.X_prime
  have hirr : ¬ HomogeneousIdeal.irrelevant (G K m) ≤ J := by
    intro h
    let i1 : Fin (m + 1) := ⟨1, by omega⟩
    have h1 : (MvPolynomial.X i1 : P K m) ∈ (HomogeneousIdeal.irrelevant (G K m)).toIdeal :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
        ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X _ _))
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 (h h1)
    have := congrArg (MvPolynomial.aeval (R := K) (fun i : Fin (m + 1) => if i = i1 then (1 : K) else 0)) hq
    simp [i1] at this
  let p : ProjectiveSpectrum (G K m) := ⟨J, hprime, hirr⟩
  let Z : Set (X0 K m) := ProjectiveSpectrum.zeroLocus (G K m) {(MvPolynomial.X 0 : P K m)}
  have hZ : IsClosed Z := ProjectiveSpectrum.isClosed_zeroLocus _ _
  have hpZ : p ∈ Z := by
    show p ∈ ProjectiveSpectrum.zeroLocus (G K m) {(MvPolynomial.X 0 : P K m)}
    rw [ProjectiveSpectrum.mem_zeroLocus]
    intro a ha
    rw [Set.mem_singleton_iff.1 ha]
    exact Ideal.subset_span rfl
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints (Z := Z) ⟨p, hpZ⟩ hZ.isLocallyClosed
  have hzc' : IsClosed {z} := mem_closedPoints_iff.1 hzc
  refine ⟨pointOfClosedPoint (hX K m) z hzc', pointOfClosedPoint_comp _ _ _, ?_⟩
  rw [pointOfClosedPoint_apply]
  have hz' : ({(MvPolynomial.X 0 : P K m)} : Set (P K m)) ⊆ z.asHomogeneousIdeal := hz
  exact hz' rfl

section OverSetup

/-- `ℙᵐ_K` as an object over `Spec K`. -/
abbrev Xsp : Over (Spec (CommRingCat.of K)) := Over.mk (hX K m)

/-- `𝔸ᵐ_K = Spec S` as an object over `Spec K`. -/
abbrev Ysp : Over (Spec (CommRingCat.of K)) := Over.mk (hY K m)

/-- `ℙᵐ_S` is the product `𝔸ᵐ × ℙᵐ` in `Over (Spec K)`. -/
def piso : P0 K m ≅ (Ysp K m ⊗ Xsp K m).left := (isPullback_pr K m).flip.isoPullback

theorem piso_hom_fst : (piso K m).hom ≫ (fst (Ysp K m) (Xsp K m)).left = p1 K m :=
  (isPullback_pr K m).flip.isoPullback_hom_fst

theorem piso_hom_snd : (piso K m).hom ≫ (snd (Ysp K m) (Xsp K m)).left = pr K m :=
  (isPullback_pr K m).flip.isoPullback_hom_snd

theorem piso_inv_p1 : (piso K m).inv ≫ p1 K m = (fst (Ysp K m) (Xsp K m)).left :=
  (Iso.inv_comp_eq (piso K m)).2 (piso_hom_fst K m).symm

theorem hom_tensor : (Ysp K m ⊗ Xsp K m).hom = (fst (Ysp K m) (Xsp K m)).left ≫ hY K m := by
  simp [Ysp]

/-- The translation action `𝔸ᵐ × ℙᵐ ⟶ ℙᵐ` as a morphism over `Spec K`. -/
def actO : Ysp K m ⊗ Xsp K m ⟶ Xsp K m :=
  Over.homMk ((piso K m).inv ≫ act K m) (by
    have h1 : (piso K m).inv ≫ p1 K m = (fst (Ysp K m) (Xsp K m)).left :=
      (Iso.inv_comp_eq (piso K m)).2 (piso_hom_fst K m).symm
    change ((piso K m).inv ≫ act K m) ≫ hX K m = (fst (Ysp K m) (Xsp K m)).left ≫ hY K m
    rw [Category.assoc, act_hX, ← Category.assoc, h1])

theorem actO_left : (actO K m).left = (piso K m).inv ≫ act K m := rfl

theorem sndO_left : (snd (Ysp K m) (Xsp K m)).left = (piso K m).inv ≫ pr K m := by
  rw [Iso.eq_inv_comp, piso_hom_snd]

/-- The origin of `𝔸ᵐ`, as a point over `Spec K`. -/
def y0O : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ Ysp K m :=
  Over.homMk (y0 K m) (by simpa using y0_hY K m)

/-- The section `ℙᵐ ⟶ 𝔸ᵐ × ℙᵐ` at the origin. -/
def s0O : Xsp K m ⟶ Ysp K m ⊗ Xsp K m := lift (toUnit _ ≫ y0O K m) (𝟙 _)

theorem s0O_left : (s0O K m).left = s0 K m ≫ (piso K m).hom := by
  refine pullback.hom_ext ?_ ?_
  · change (s0O K m).left ≫ (fst (Ysp K m) (Xsp K m)).left =
      (s0 K m ≫ (piso K m).hom) ≫ (fst (Ysp K m) (Xsp K m)).left
    rw [← Over.comp_left, s0O, lift_fst, Category.assoc, piso_hom_fst, s0_p1]
    simp [y0O, hX]
  · change (s0O K m).left ≫ (snd (Ysp K m) (Xsp K m)).left =
      (s0 K m ≫ (piso K m).hom) ≫ (snd (Ysp K m) (Xsp K m)).left
    rw [← Over.comp_left, s0O, lift_snd, Category.assoc, piso_hom_snd, s0_pr]
    rfl

theorem s0O_act : s0O K m ≫ actO K m = 𝟙 _ := by
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, actO_left, s0O_left, Category.assoc, Iso.hom_inv_id_assoc, s0_act]
  rfl

theorem s0O_snd : s0O K m ≫ snd (Ysp K m) (Xsp K m) = 𝟙 _ := lift_snd _ _

theorem lift_y0O (x : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ Xsp K m) :
    lift (y0O K m) x = x ≫ s0O K m := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst, Category.assoc, s0O, lift_fst, ← Category.assoc,
      Subsingleton.elim (x ≫ toUnit (Xsp K m)) (𝟙 _), Category.id_comp]
  · rw [lift_snd, Category.assoc, s0O_snd, Category.comp_id]

end OverSetup

theorem uC_hX_kC : uC K m ≫ hX K m = Spec.map (CommRingCat.ofHom (kC K m)) := by
  rw [uC, hX, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
  simp [kC, Stacks.AlgebraicGeometry.ProjPolyChart.coeffToAway, HomogeneousLocalization.algebraMap_eq]

theorem chi0_kC (c : K) : chi0 K m (kC K m c) = c := by
  have h : kC K m c = Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0 (MvPolynomial.C c) := by
    rw [show Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0 (MvPolynomial.C c) =
      Stacks.AlgebraicGeometry.ProjPolyChart.chartHom K m 0 (MvPolynomial.C c) from rfl,
      Stacks.AlgebraicGeometry.ProjPolyChart.chartHom_C]
    rfl
  rw [h]
  show MvPolynomial.aeval (fun _ => (0 : K))
    ((Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0).symm
      ((Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0) (MvPolynomial.C c))) = c
  rw [RingEquiv.symm_apply_apply, MvPolynomial.aeval_C]
  rfl

section Invariance

open scoped CategoryTheory.MonObj

variable (B' : Over (Spec (CommRingCat.of K))) [GrpObj B']

theorem act_invariant [IsAlgClosed K] (hm : 1 ≤ m) [IsSeparated B'.hom]
    [LocallyOfFiniteType B'.hom] (g : X0 K m ⟶ B'.left) (hg : g ≫ B'.hom = hX K m) :
    act K m ≫ g = pr K m ≫ g := by
  have : IsIntegral (Ysp K m ⊗ Xsp K m).left := IsIntegral.of_isIso (piso K m).hom
  have : IsProper (Xsp K m).hom := inferInstanceAs (IsProper (hX K m))
  have : IsSeparated (Ysp K m).hom := inferInstanceAs (IsSeparated (hY K m))
  have : LocallyOfFiniteType (Ysp K m).hom := inferInstanceAs (LocallyOfFiniteType (hY K m))
  obtain ⟨x, hx, hxm⟩ := exists_pointInfty K m hm
  let x₀ : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ Xsp K m := Over.homMk x (by simpa using hx)
  let gO : Xsp K m ⟶ B' := Over.homMk g hg
  let F : Ysp K m ⊗ Xsp K m ⟶ B' :=
    (actO K m ≫ gO) * (snd (Ysp K m) (Xsp K m) ≫ gO)⁻¹
  have hF : ∀ x : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ Xsp K m,
      lift (y0O K m) x ≫ F = 1 := by
    intro x
    have e0 : lift (y0O K m) x ≫ actO K m = x := by
      rw [lift_y0O, Category.assoc, s0O_act, Category.comp_id]
    have e1 : lift (y0O K m) x ≫ actO K m ≫ gO = x ≫ gO := by
      rw [← Category.assoc, e0]
    have e2 : lift (y0O K m) x ≫ snd (Ysp K m) (Xsp K m) ≫ gO = x ≫ gO := by
      rw [← Category.assoc, lift_snd]
    show lift (y0O K m) x ≫ ((actO K m ≫ gO) * (snd (Ysp K m) (Xsp K m) ≫ gO)⁻¹) = 1
    rw [MonObj.comp_mul, GrpObj.comp_inv, e1, e2]
    exact mul_inv_cancel _
  have hrig := rigidity_aux (Xsp K m) (Ysp K m) B' F (y0O K m) 1 x₀ hF
  set ρ : Ysp K m ⊗ Xsp K m ⟶ Ysp K m ⊗ Xsp K m :=
    lift (fst (Ysp K m) (Xsp K m)) (fst (Ysp K m) (Xsp K m) ≫ toUnit (Ysp K m) ≫ x₀) with hρdef
  have hρ : ρ ≫ actO K m = ρ ≫ snd (Ysp K m) (Xsp K m) := by
    refine Over.OverMorphism.ext ?_
    rw [Over.comp_left, Over.comp_left, actO_left, sndO_left, ← Category.assoc, ← Category.assoc]
    have hρfst : ρ.left ≫ (fst (Ysp K m) (Xsp K m)).left = (fst (Ysp K m) (Xsp K m)).left := by
      rw [← Over.comp_left, hρdef, lift_fst]
    have hfX : ((ρ.left ≫ (piso K m).inv) ≫ act K m) ≫ hX K m =
        (Ysp K m ⊗ Xsp K m).hom := by
      rw [Category.assoc, Category.assoc, act_hX, ← Category.assoc (piso K m).inv, piso_inv_p1,
        ← Category.assoc, hρfst, hom_tensor]
    have hgX : ((ρ.left ≫ (piso K m).inv) ≫ pr K m) ≫ hX K m =
        (Ysp K m ⊗ Xsp K m).hom := by
      rw [Category.assoc, Category.assoc, (isPullback_pr K m).w, ← Category.assoc (piso K m).inv,
        piso_inv_p1, ← Category.assoc, hρfst, hom_tensor]
    have : LocallyOfFiniteType (((ρ.left ≫ (piso K m).inv) ≫ act K m) ≫ hX K m) := by
      rw [hfX]
      change LocallyOfFiniteType ((fst (Ysp K m) (Xsp K m)).left ≫ hY K m)
      have : LocallyOfFiniteType (fst (Ysp K m) (Xsp K m)).left := by dsimp; infer_instance
      infer_instance
    refine ext_of_apply_eq (hX K m) Set.univ isClosed_univ.isLocallyClosed dense_univ ?_
      (hfX.trans hgX.symm)
    intro z _ _
    have hρsnd : ρ.left ≫ (snd (Ysp K m) (Xsp K m)).left = (fst (Ysp K m) (Xsp K m)).left ≫
        (toUnit (Ysp K m) ≫ x₀).left := by
      rw [← Over.comp_left, hρdef, lift_snd, Over.comp_left]
    have hw : pr K m ((piso K m).inv (ρ.left z)) = x (pt K) := by
      have e1 : pr K m ((piso K m).inv (ρ.left z)) = (snd (Ysp K m) (Xsp K m)).left (ρ.left z) := by
        rw [sndO_left]; rfl
      have e2 := congrArg (fun f => f z) hρsnd
      simp only [Scheme.Hom.comp_apply] at e2
      rw [e1, e2]
      change x₀.left _ = _
      exact congrArg x (Subsingleton.elim _ _)
    have hmem : (xx K m 0) ∈ ((piso K m).inv (ρ.left z)).asHomogeneousIdeal := by
      have : (MvPolynomial.X 0 : P K m) ∈ (pr K m ((piso K m).inv (ρ.left z))).asHomogeneousIdeal := by
        rw [hw]; exact hxm
      rw [pr_asHomogeneousIdeal] at this
      exact this
    exact act_apply_eq_pr K m _ hmem
  have hρF : ρ ≫ F = 1 := by
    show ρ ≫ ((actO K m ≫ gO) * (snd (Ysp K m) (Xsp K m) ≫ gO)⁻¹) = 1
    rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hρ, Category.assoc]
    exact mul_inv_cancel _
  have hF1 : F = 1 := hrig.trans hρF
  have hA : actO K m ≫ gO = snd (Ysp K m) (Xsp K m) ≫ gO := mul_inv_eq_one.1 hF1
  have hL := congrArg Over.Hom.left hA
  rw [Over.comp_left, Over.comp_left, actO_left, sndO_left] at hL
  simp only [Over.homMk_left, Category.assoc] at hL
  exact (cancel_epi (piso K m).inv).1 hL

/-- **Core theorem.** Over an algebraically closed field, a morphism from `ℙᵐ` to a separated
group scheme of finite type is constant. -/
theorem core_const [IsAlgClosed K] (hm : 1 ≤ m) [IsSeparated B'.hom]
    [LocallyOfFiniteType B'.hom] (g : X0 K m ⟶ B'.left) (hg : g ≫ B'.hom = hX K m)
    (x y : X0 K m) : g x = g y := by
  have hinv := act_invariant K m B' hm g hg
  have hc := chart_const K m g hinv
  set b : Spec (CommRingCat.of K) ⟶ B'.left :=
    Spec.map (CommRingCat.ofHom (chi0 K m)) ≫ uC K m ≫ g with hbdef
  have hb : b ≫ B'.hom = 𝟙 _ := by
    rw [hbdef, Category.assoc, Category.assoc, hg, uC_hX_kC, ← Spec.map_comp, ← Spec.map_id]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
    exact chi0_kC K m c
  have hbc : IsClosedImmersion b := isClosedImmersion_of_comp_eq_id B'.hom b hb
  have hclosed : IsClosed {b (pt K)} := by
    have : ({b (pt K)} : Set B'.left) = Set.range b := by
      ext w
      simp only [Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro rfl; exact ⟨pt K, rfl⟩
      · rintro ⟨v, rfl⟩; exact congrArg b (Subsingleton.elim _ _)
    rw [this]
    exact b.isClosedEmbedding.isClosed_range
  have hconst : ∀ w : Spec (CommRingCat.of (C K m)), g (uC K m w) = b (pt K) := by
    intro w
    have := congrArg (fun f => f w) hc
    simp only [Scheme.Hom.comp_apply] at this
    rw [this]
    exact congrArg b (Subsingleton.elim _ _)
  have hne : Nonempty (Spec (CommRingCat.of (C K m))) := by
    have : Nontrivial (C K m) := (chi0 K m).domain_nontrivial
    exact inferInstance
  have : IsOpenImmersion (uC K m) := by unfold uC; infer_instance
  have hdense : Dense (Set.range (uC K m)) :=
    (uC K m).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have hT : IsClosed (g ⁻¹' {b (pt K)}) := hclosed.preimage g.continuous
  have hall : ∀ z, g z = b (pt K) := by
    intro z
    have : z ∈ closure (Set.range (uC K m)) := by rw [hdense.closure_eq]; trivial
    exact closure_minimal (by rintro _ ⟨w, rfl⟩; exact hconst w) hT this
  rw [hall x, hall y]

end Invariance

end KLOS.AV.Transl

end
