module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.BaseChange

set_option maxSynthPendingDepth 3

/-!
# D5a (dimension): the generic fibre of a constant pair

For `U` an integral `k`-scheme with generic point `η` and `K = κ(η)`, base change to `Spec K` turns a
constant pair `τ : B ×_k U ⟶ 𝒥` into a homomorphism of abelian varieties over `K` with finite kernel.
This gives `CPair.dim_bound` and `CPair.Le.dim_le`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] (U : Over (Spec (.of k))) [IsIntegral U.left]

/-- The function field `K = κ(η)` of the integral `k`-scheme `U`. -/
abbrev genK : Type u := U.left.residueField (genericPoint U.left)

/-- The canonical morphism `Spec K ⟶ U` from the generic point. -/
abbrev genG : Spec (.of (genK U)) ⟶ U.left := U.left.fromSpecResidueField (genericPoint U.left)

instance : Algebra k (genK U) :=
  (Classical.choose (Spec.map_surjective (genG U ≫ U.hom))).hom.toAlgebra

theorem genG_comp : genG U ≫ U.hom = Spec.map (CommRingCat.ofHom (algebraMap k (genK U))) :=
  (Classical.choose_spec (Spec.map_surjective (genG U ≫ U.hom))).symm

theorem range_genG_subset (W : U.left.Opens) (hW : Nonempty W) : Set.range (genG U) ⊆ W := by
  rintro _ ⟨t, rfl⟩
  rw [Scheme.fromSpecResidueField_apply]
  obtain ⟨⟨w, hw⟩⟩ := hW
  exact ((genericPoint_spec U.left).mem_open_set_iff W.isOpen).2 ⟨w, trivial, hw⟩

/-- If `τ : X ⟶ 𝒥` in `Over V` is finite over an open `W ⊆ V`, then its base change along
`gV : T ⟶ V` with image in `W` is finite. -/
theorem isFinite_pullback_map {V T : Scheme.{u}} {X 𝒥 : Over V} (τ : X ⟶ 𝒥) (W : V.Opens)
    (hτ : IsFinite (τ.left ∣_ (𝒥.hom ⁻¹ᵁ W))) (gV : T ⟶ V) (hg : Set.range gV ⊆ W) :
    IsFinite ((Over.pullback gV).map τ).left := by
  have sq1 := KLOS.AV.isPullback_pullback_map gV τ
  set W' : 𝒥.left.Opens := 𝒥.hom ⁻¹ᵁ W with hW'
  set P : X.left.Opens := τ.left ⁻¹ᵁ W' with hP
  have sq2 : IsPullback P.ι (τ.left ∣_ W') τ.left W'.ι :=
    (isPullback_morphismRestrict τ.left W').flip
  -- `fst_𝒥` lands in `W'`
  have hcomm : pullback.fst 𝒥.hom gV ≫ 𝒥.hom = pullback.snd 𝒥.hom gV ≫ gV :=
    pullback.condition
  have hr1 : Set.range (pullback.fst 𝒥.hom gV) ⊆ Set.range W'.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    show 𝒥.hom (pullback.fst 𝒥.hom gV z) ∈ W
    have := congrArg (fun φ => φ z) hcomm
    simp only [Scheme.Hom.comp_apply] at this
    rw [this]
    exact hg ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l ≫ W'.ι = pullback.fst 𝒥.hom gV :=
    ⟨IsOpenImmersion.lift W'.ι _ hr1, IsOpenImmersion.lift_fac _ _ _⟩
  have hr2 : Set.range (pullback.fst X.hom gV) ⊆ Set.range P.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    show τ.left (pullback.fst X.hom gV z) ∈ W'
    have := congrArg (fun φ => φ z) sq1.w
    simp only [Scheme.Hom.comp_apply] at this
    rw [this, ← hl]
    exact (l _).2
  obtain ⟨q, hq⟩ : ∃ q, q ≫ P.ι = pullback.fst X.hom gV :=
    ⟨IsOpenImmersion.lift P.ι _ hr2, IsOpenImmersion.lift_fac _ _ _⟩
  have hw : q ≫ (τ.left ∣_ W') = ((Over.pullback gV).map τ).left ≫ l := by
    rw [← cancel_mono W'.ι, Category.assoc, Category.assoc, hl, ← sq2.w, ← Category.assoc, hq]
    exact sq1.w
  have sq3 : IsPullback q ((Over.pullback gV).map τ).left (τ.left ∣_ W') l := by
    refine IsPullback.of_right ?_ hw sq2
    rw [hq, hl]
    exact sq1
  exact MorphismProperty.of_isPullback sq3 (P := @IsFinite) hτ

section Transfer

variable {K : Type u} [Field K] {A A' : Over (Spec (.of K))} [GrpObj A] [GrpObj A']

theorem isAbelianVariety_of_iso (e : A ≅ A') [IsAbelianVariety K A'] : IsAbelianVariety K A := by
  have hw : e.hom.left ≫ A'.hom = A.hom := Over.w e.hom
  haveI : IsIso e.hom.left := inferInstance
  haveI : Nonempty A.left := ⟨(e.inv.left) (Classical.arbitrary A'.left)⟩
  haveI : IsIntegral A.left := isIntegral_of_isOpenImmersion e.hom.left
  have h1 : IsSeparated (e.hom.left ≫ A'.hom) := inferInstance
  have h2 : LocallyOfFiniteType (e.hom.left ≫ A'.hom) := inferInstance
  have h3 : QuasiCompact (e.hom.left ≫ A'.hom) := inferInstance
  have h4 : IsProper (e.hom.left ≫ A'.hom) := inferInstance
  have h5 : GeometricallyIntegral (e.hom.left ≫ A'.hom) := by
    rw [GeometricallyIntegral.eq_geometrically,
      MorphismProperty.cancel_left_of_respectsIso (geometrically IsIntegral) e.hom.left,
      ← GeometricallyIntegral.eq_geometrically]
    infer_instance
  rw [hw] at h1 h2 h3 h4 h5
  haveI : IsVariety K A.hom := {}
  haveI : IsProperVariety K A.hom := {}
  exact ⟨⟩

theorem dim_of_iso (e : A ≅ A') :
    Stacks.Groupoids.abelianVarietyDimension A = Stacks.Groupoids.abelianVarietyDimension A' := by
  have h : topologicalKrullDim A.left = topologicalKrullDim A'.left :=
    IsHomeomorph.topologicalKrullDim_eq _ ((Over.forget _).mapIso e).hom.homeomorph.isHomeomorph
  unfold Stacks.Groupoids.abelianVarietyDimension
  rw [h]

end Transfer

section GenericFibre

open scoped CategoryTheory.Obj

/-- The generic fibre `X_η` of an object of `Over U`, as an object over `Spec K`. -/
abbrev genFib (X : Over U.left) : Over (Spec (.of (genK U))) := (Over.pullback (genG U)).obj X

/-- The generic fibre of `B ×_k U` is the base change `B_K`. -/
def genFibConstIso (B : Over (Spec (.of k))) :
    genFib U (constOver U B) ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k (genK U))))).obj B :=
  ((Over.pullbackComp (genG U) U.hom).app B).symm ≪≫
    eqToIso (congrArg (fun g => (Over.pullback g).obj B) (genG_comp U))

theorem genFib_const (B : Over (Spec (.of k))) [GrpObj B] [IsAbelianVariety k B] :
    IsAbelianVariety (genK U) (genFib U (constOver U B)) ∧
      Stacks.Groupoids.abelianVarietyDimension (genFib U (constOver U B)) =
        Stacks.Groupoids.abelianVarietyDimension B := by
  refine ⟨isAbelianVariety_of_iso (genFibConstIso U B) (A' := _), ?_⟩
  rw [dim_of_iso (genFibConstIso U B)]
  exact KLOS.AV.abelianVarietyDimension_pullback B

variable {U}

/-- The generic fibre of an abelian scheme is an abelian variety over `K`. -/
theorem isAbelianVariety_genFib (𝒥 : Over U.left) [GrpObj 𝒥] [IsAbelianScheme 𝒥] :
    IsAbelianVariety (genK U) (genFib U 𝒥) :=
  @isAbelianVariety_of_iso (genK U) _ (genFib U 𝒥) ((Over.pullback (genG U)).mapGrp.obj (.mk 𝒥)).X
    _ ((Over.pullback (genG U)).mapGrp.obj (.mk 𝒥)).grp (Iso.refl _)
    (IsAbelianScheme.fibre_isAbelianVariety (genericPoint U.left))

/-- The generic fibre of the homomorphism of a constant pair is finite. -/
theorem isFinite_genFib_map {B : Over (Spec (.of k))} [GrpObj B] {𝒥 : Over U.left} [GrpObj 𝒥]
    (τ : constOver U B ⟶ 𝒥) (hτ : FiniteGenericKernel τ) :
    IsFinite ((Over.pullback (genG U)).map τ).left := by
  obtain ⟨W, hW, hfin⟩ := hτ
  exact isFinite_pullback_map τ W hfin (genG U) (range_genG_subset U W hW)

theorem exists_dim_bound (𝒥 : Over U.left) [GrpObj 𝒥] [IsAbelianScheme 𝒥]
    (B : Over (Spec (.of k))) [GrpObj B] (τ : constOver U B ⟶ 𝒥) (h : IsConstantPair U 𝒥 B τ) :
    Stacks.Groupoids.abelianVarietyDimension B ≤
      Stacks.Groupoids.abelianVarietyDimension (genFib U 𝒥) := by
  haveI := h.abelianVariety
  obtain ⟨hAb, hdim⟩ := genFib_const U B
  haveI := hAb
  haveI := isAbelianVariety_genFib 𝒥
  haveI := isFinite_genFib_map τ h.finiteGenericKernel
  rw [← hdim]
  exact KLOS.AV.dim_le_of_isFinite ((Over.pullback (genG U)).map τ)

theorem isFinite_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsFinite (f ≫ g)]
    [IsSeparated g] : IsFinite f := by
  haveI : IsProper f := IsProper.of_comp f g
  haveI : LocallyQuasiFinite f := LocallyQuasiFinite.of_comp f g
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

theorem exists_dim_le (𝒥 : Over U.left) [GrpObj 𝒥] [IsAbelianScheme 𝒥] (p q : CPair U 𝒥)
    (h : p.Le q) :
    Stacks.Groupoids.abelianVarietyDimension p.B ≤ Stacks.Groupoids.abelianVarietyDimension q.B := by
  obtain ⟨n, hh, hn, hmon, e⟩ := h
  haveI := p.isConst.abelianVariety
  haveI := q.isConst.abelianVariety
  obtain ⟨hAp, hdp⟩ := genFib_const U p.B
  obtain ⟨hAq, hdq⟩ := genFib_const U q.B
  haveI := hAp
  haveI := hAq
  haveI := isAbelianVariety_genFib 𝒥
  haveI hfp := isFinite_genFib_map p.τ p.isConst.finiteGenericKernel
  set F := Over.pullback (genG U)
  have e' : (F.map p.τ) ^ n = F.map ((Over.pullback U.hom).map hh) ≫ F.map q.τ := by
    rw [← F.map_comp, ← e]
    exact (map_pow (Functor.homMonoidHom F (X := constOver U p.B) (M := 𝒥)) p.τ n).symm
  have hn' : ((n : ℤ)) ≠ 0 := by exact_mod_cast hn.ne'
  have hfl := Stacks.Groupoids.isFiniteLocallyFreeOfRank_zpow_id (genK U) (genFib U 𝒥) n hn'
  haveI : IsFinite ((𝟙 (genFib U 𝒥) : genFib U 𝒥 ⟶ genFib U 𝒥) ^ (n : ℤ)).left :=
    @Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank _ _ _ _ hfl
  haveI : IsFinite ((F.map p.τ) ^ n).left := by
    have : (F.map p.τ) ^ n = F.map p.τ ≫ (𝟙 (genFib U 𝒥) : genFib U 𝒥 ⟶ genFib U 𝒥) ^ (n : ℤ) := by
      rw [GrpObj.comp_zpow, Category.comp_id, zpow_natCast]
    rw [this, Over.comp_left]
    infer_instance
  have hsep : IsSeparated (F.map q.τ).left := by
    have : IsSeparated ((F.map q.τ).left ≫ (genFib U 𝒥).hom) := by
      rw [Over.w]; infer_instance
    exact IsSeparated.of_comp _ (genFib U 𝒥).hom
  haveI : IsFinite ((F.map ((Over.pullback U.hom).map hh)).left ≫ (F.map q.τ).left) := by
    rw [← Over.comp_left, ← e', ]
    infer_instance
  haveI : IsFinite (F.map ((Over.pullback U.hom).map hh)).left :=
    isFinite_of_comp _ (F.map q.τ).left
  rw [← hdp, ← hdq]
  exact KLOS.AV.dim_le_of_isFinite (F.map ((Over.pullback U.hom).map hh))

end GenericFibre

end KLOS.Descent

end
