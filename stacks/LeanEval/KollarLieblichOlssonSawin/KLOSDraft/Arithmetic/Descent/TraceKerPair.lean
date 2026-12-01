module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceKerPts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRebase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDataOfPts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FibrePointsFinite
public import Mathlib.AlgebraicGeometry.AffineSpace

set_option maxSynthPendingDepth 3

/-!
# D-iv consumer: generic finiteness of the kernel for point-level pairs and `TraceData`

* `PairGenericKernelFinite P`: the kernel of the point-level pair `P` is finite on `Ω₀`-points
  for an injective `ψ : S → Ω₀` (`Ω₀` algebraically closed) — the pointwise shadow of "finite generic kernel".
* `pairGKF_ptsPairOfTau` (D-i side, from `finite_kernel_pts`), `pairGKF_transport` (along the point
  isomorphism of `spread_pair`), `genericKernelFinite_of_pair` (to `GenericKernelFinite Tr`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory Polynomial TensorProduct
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec

universe u

namespace KLOS.Descent

section Def

variable {k₀ : Type u} [Field k₀] {S : Type u} [CommRing S] [Algebra k₀ S]
  {J : Over (Spec (CommRingCat.of S))} [GrpObj J] {k₁ : Type u} [Field k₁] [Algebra k₀ k₁]
  {B : Over (Spec (CommRingCat.of k₁))} [GrpObj B]

/-- The kernel of the point-level pair `P` is finite on the `Ω₀`-points over a generic point
(`ψ : S → Ω₀` injective, `Ω₀` algebraically closed). -/
def PairGenericKernelFinite (P : PtsPairData k₀ S J k₁ B) : Prop :=
  ∃ (Ω₀ : Type u) (_ : Field Ω₀) (_ : IsAlgClosed Ω₀) (θ : k₁ →+* Ω₀) (ψ : S →+* Ω₀)
    (hc : θ.comp (algebraMap k₀ k₁) = ψ.comp (algebraMap k₀ S)),
    Function.Injective ψ ∧ Finite {x : PtsAt B θ // P.τ θ ψ hc x = 1}

end Def

/-- (3) transport of `PairGenericKernelFinite` along a natural-in-`τ` bijection of points. -/
theorem pairGKF_transport {k₀ : Type u} [Field k₀] {S : Type u} [CommRing S] [Algebra k₀ S]
    {J : Over (Spec (CommRingCat.of S))} [GrpObj J] {k₁ L : Type u} [Field k₁] [Field L]
    [Algebra k₀ k₁] [Algebra k₀ L] [Algebra k₁ L] [IsScalarTower k₀ k₁ L]
    {B₁ : Over (Spec (CommRingCat.of k₁))} [GrpObj B₁]
    {B' : Over (Spec (CommRingCat.of L))} [GrpObj B']
    (P₁ : PtsPairData k₀ S J k₁ B₁) (P' : PtsPairData k₀ S J L B')
    (e : ∀ {R : Type u} [CommRing R] (θ : L →+* R),
      PtsAt B₁ (θ.comp (algebraMap k₁ L)) ≃* PtsAt B' θ)
    (he_tau : ∀ {R : Type u} [CommRing R] (θ : L →+* R) (ψ : S →+* R)
      (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S))
      (x : PtsAt B₁ (θ.comp (algebraMap k₁ L))),
      P'.τ θ ψ h (e θ x) =
        P₁.τ (θ.comp (algebraMap k₁ L)) ψ (by rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]; exact h) x)
    (hP : PairGenericKernelFinite P') : PairGenericKernelFinite P₁ := by
  obtain ⟨Ω₀, _, hΩ, θ, ψ, hc, hψ, hfin⟩ := hP
  refine ⟨Ω₀, ‹_›, hΩ, θ.comp (algebraMap k₁ L), ψ, ?_, hψ, ?_⟩
  · rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]; exact hc
  · refine Finite.of_injective (fun x : {x : PtsAt B₁ (θ.comp (algebraMap k₁ L)) //
        P₁.τ (θ.comp (algebraMap k₁ L)) ψ _ x = 1} => (⟨e θ x.1, ?_⟩ :
        {x : PtsAt B' θ // P'.τ θ ψ hc x = 1})) ?_
    · rw [he_tau θ ψ hc x.1]; exact x.2
    · intro x y hxy
      exact Subtype.ext ((e θ).injective (congrArg Subtype.val hxy))

theorem exists_algClosed_inj (T : Type u) [CommRing T] [IsDomain T] :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (χ : T →+* Ω), Function.Injective χ :=
  ⟨AlgebraicClosure (FractionRing T), inferInstance, inferInstance,
    (algebraMap (FractionRing T) (AlgebraicClosure (FractionRing T))).comp
      (algebraMap T (FractionRing T)),
    (algebraMap (FractionRing T) (AlgebraicClosure (FractionRing T))).injective.comp
      (IsFractionRing.injective T (FractionRing T))⟩

section ProjJ

variable {k : Type u} [Field k] (f : k[X])
  (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
  {kbar : Type u} [Field kbar] [Algebra k kbar] (k₁ : IntermediateField k kbar)
  (f₁ : k₁ ⊗[k] Localization.Away f)

theorem projJ_one {R : Type u} [CommRing R] (χ : Localization.Away (f₀Of f k₁ f₁) →+* R)
    {θ' : Localization.Away f →+* R}
    (hθ : χ.comp ((algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom)
      = θ') :
    projJ f J k₁ f₁ χ hθ 1 = 1 := by
  unfold projJ projL
  have h1 : pullProj (algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))) (Jbar kbar J) χ rfl
      (1 : PtsAt (Jloc (f₀Of f k₁ f₁) (Jbar kbar J)) χ) = 1 := pullProj_one _ _ _ _
  rw [h1]
  exact pullProj_one _ _ _ _

theorem projJ_injective {R : Type u} [CommRing R] (χ : Localization.Away (f₀Of f k₁ f₁) →+* R)
    {θ' : Localization.Away f →+* R}
    (hθ : χ.comp ((algebraMap (kbar ⊗[k] Localization.Away f)
      (Localization.Away (f₀Of f k₁ f₁))).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom)
      = θ') :
    Function.Injective (projJ f J k₁ f₁ χ hθ (R := R)) := by
  intro y z h
  unfold projJ at h
  have := pullProj_injective _ _ _ _ h
  exact pullProj_injective _ _ _ _ this

end ProjJ

/-- `includeRight` sends `algebraMap R B c` to the image of `algebraMap R A c`. -/
theorem includeRight_algebraMap_eq {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (c : R) :
    Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B) (algebraMap R B c) =
      algebraMap A (A ⊗[R] B) (algebraMap R A c) := by
  simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]

/-- (2) the pair attached to a scheme-level homomorphism with finite generic kernel. -/
theorem pairGKF_ptsPairOfTau {k : Type u} [Field k] (f : k[X])
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
    {kbar : Type u} [Field kbar] [Algebra k kbar] (k₁ : IntermediateField k kbar)
    (f₁ : k₁ ⊗[k] Localization.Away f)
    [IsDomain (Localization.Away (f₀Of f k₁ f₁))]
    {B : Over (Spec (CommRingCat.of kbar))} [GrpObj B]
    (τ : (baseChangeFun kbar (Localization.Away (f₀Of f k₁ f₁))).obj B ⟶
      Jloc (f₀Of f k₁ f₁) (Jbar kbar J)) [IsMonHom τ]
    (hτ : @FiniteGenericKernel kbar _
      (Over.mk (specStruct kbar (Localization.Away (f₀Of f k₁ f₁))) :
        Over (Spec (CommRingCat.of kbar))) B _
      (Jloc (f₀Of f k₁ f₁) (Jbar kbar J)) (Jloc.grp _ _) τ) :
    PairGenericKernelFinite (ptsPairOfTau f J k₁ f₁ τ) := by
  obtain ⟨Ω, _, hΩ, χ, hχ⟩ := exists_algClosed_inj (Localization.Away (f₀Of f k₁ f₁))
  let θ : kbar →+* Ω := χ.comp (algebraMap kbar (Localization.Away (f₀Of f k₁ f₁)))
  let ψ : Localization.Away f₁ →+* Ω := χ.comp ((tensorAwayIso (Localization.Away f) k₁ f₁).toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := k₁) (A := kbar) (B := Localization.Away f₁)).toRingHom)
  have hc : θ.comp (algebraMap k₁ kbar) = ψ.comp (algebraMap k₁ (Localization.Away f₁)) := by
    ext c
    refine congrArg χ ?_
    have h1 := includeRight_algebraMap_eq (R := k₁) (A := kbar) (B := Localization.Away f₁) c
    exact ((tensorAwayIso (Localization.Away f) k₁ f₁).commutes (algebraMap k₁ kbar c)).symm.trans
      (congrArg (tensorAwayIso (Localization.Away f) k₁ f₁) h1.symm)
  refine ⟨Ω, inferInstance, inferInstance, θ, ψ, hc, ?_, ?_⟩
  · intro a b hab
    have h1 := hχ hab
    have h2 := (tensorAwayIso (Localization.Away f) k₁ f₁).injective h1
    exact Algebra.TensorProduct.includeRight_injective (algebraMap k₁ kbar).injective h2
  · letI : Algebra kbar Ω := θ.toAlgebra
    letI : Algebra (Localization.Away (f₀Of f k₁ f₁)) Ω := χ.toAlgebra
    haveI : IsScalarTower kbar (Localization.Away (f₀Of f k₁ f₁)) Ω :=
      IsScalarTower.of_algebraMap_eq (fun c => rfl)
    have hfin : Finite {x : PtsAt B θ // evalAt τ (x : constPts B Ω) = 1} :=
      finite_kernel_pts B _ τ hτ θ χ hχ rfl
    refine Finite.of_injective (fun x : {x : PtsAt B θ //
        (ptsPairOfTau f J k₁ f₁ τ).τ θ ψ hc x = 1} => (⟨x.1, ?_⟩ :
        {x : PtsAt B θ // evalAt τ (x : constPts B Ω) = 1})) ?_
    · have h1 := ptsPairOfTau_spec f J k₁ f₁ τ θ χ rfl ψ rfl hc x.1
      have h2 := (congrArg (pullProj (toS (Localization.Away f) k₁ f₁) J ψ rfl) x.2).trans
        (pullProj_one (toS (Localization.Away f) k₁ f₁) J ψ rfl)
      have h3 := tauAux_eq_evalAt f J k₁ f₁ τ θ χ rfl (spec_hθ f k₁ f₁ χ ψ rfl) x.1
      exact projJ_injective f J k₁ f₁ χ _ (h3.symm.trans ((h1.symm.trans h2).trans
        (projJ_one f J k₁ f₁ χ _).symm))
    · intro x y hxy
      exact Subtype.ext (congrArg (fun z : {x : PtsAt B θ // evalAt τ (x : constPts B Ω) = 1} => z.1) hxy)

/-- `lift1 θ ψ` is injective if `ψ` is and `k₁/k` is algebraic. -/
theorem lift1_injective_of_algebraic {k : Type u} [Field k] (f : k[X]) (k₁ : Type u) [Field k₁]
    [Algebra k k₁] [Algebra.IsAlgebraic k k₁] {R : Type u} [Field R] (θ : k₁ →+* R)
    (ψ : Localization.Away f →+* R)
    (h : θ.comp (algebraMap k k₁) = ψ.comp (algebraMap k (Localization.Away f)))
    (hψ : Function.Injective ψ) (hθ : Function.Injective θ) :
    Function.Injective (lift1 f k₁ θ ψ h) := by
  letI : Algebra k₁ R := θ.toAlgebra
  letI : Algebra k R := (θ.comp (algebraMap k k₁)).toAlgebra
  haveI : IsScalarTower k k₁ R := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set r : R := ψ (algebraMap k[X] (Localization.Away f) X) with hr
  have hf0 : f ≠ 0 := by
    rintro rfl
    have := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (0 : k[X])) (0 : k[X])).map ψ
    simp at this
  have hinj1 : Function.Injective (algebraMap k[X] (Localization.Away f)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  have htk : Transcendental k r := by
    rw [transcendental_iff_injective]
    have : (Polynomial.aeval r : k[X] →ₐ[k] R).toRingHom = ψ.comp (algebraMap k[X] (Localization.Away f)) := by
      apply Polynomial.ringHom_ext
      · intro c
        have := congrArg (fun g => g c) h
        have e3 : algebraMap k[X] (Localization.Away f) (C c) = algebraMap k (Localization.Away f) c :=
          (IsScalarTower.algebraMap_apply k k[X] (Localization.Away f) c).symm
        simp only [RingHom.coe_comp, Function.comp_apply, e3]
        exact (Polynomial.aeval_C (R := k) r c).trans this
      · simp [hr]
    intro a b hab
    apply hinj1; apply hψ
    have key : ∀ a, Polynomial.aeval r a = ψ (algebraMap k[X] (Localization.Away f) a) :=
      fun a => congrArg (fun g => g a) this
    rw [key, key] at hab
    exact hab
  have htk1 : Transcendental k₁ r := fun hal => htk (hal.restrictScalars k)
  rw [transcendental_iff_injective] at htk1
  have hpoly : Function.Injective (Polynomial.eval₂RingHom θ r) := htk1
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨q, ⟨_, n, rfl⟩⟩, hq⟩ := IsLocalization.surj (Submonoid.powers (f.map (algebraMap k k₁))) x
  have hq' : lift1 f k₁ θ ψ h (algebraMap k₁[X] (A1 f k₁) q) = 0 := by
    rw [← hq, map_mul, hx, zero_mul]
  have hq0 : q = 0 := by
    apply hpoly
    simpa [lift1, IsLocalization.Away.lift] using hq'
  have hunit : IsUnit (algebraMap k₁[X] (A1 f k₁) ((f.map (algebraMap k k₁)) ^ n)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := A1 f k₁) _).pow n
  rw [hq0, map_zero] at hq
  exact (hunit.mul_left_eq_zero).mp hq

/-- (4, scheme level) finitely many `Ω₀`-points in the kernel over an injective `ψ₁` ⇒ the
generic fibre of the kernel is finite. -/
theorem genericKernelFinite_of_pts {k : Type u} [Field k] {f : k[X]}
    {J : Over (Spec (CommRingCat.of (Localization.Away f)))} [GrpObj J] (Tr : TraceData f J)
    (hf : f ≠ 0) (Ω₀ : Type u) [Field Ω₀] [IsAlgClosed Ω₀] (ψ₁ : A1 f Tr.k₁ →+* Ω₀)
    (hψ₁ : Function.Injective ψ₁)
    (hfin : Finite {y : PtsAt Tr.𝒜 ψ₁ // y ≫ Tr.τsch = 1}) : GenericKernelFinite Tr := by
  set a : Spec (CommRingCat.of Ω₀) ⟶ Spec (CommRingCat.of (A1 f Tr.k₁)) :=
    Spec.map (CommRingCat.ofHom ψ₁) with ha
  have hη : η[Tr.𝒥].left ≫ Tr.𝒥.hom = 𝟙 _ := Over.w η[Tr.𝒥]
  have hsnd : pullback.snd Tr.τsch.left η[Tr.𝒥].left = kerHom Tr.τsch := by
    show _ = pullback.fst Tr.τsch.left η[Tr.𝒥].left ≫ Tr.𝒜.hom
    rw [← Over.w Tr.τsch, ← Category.assoc, pullback.condition, Category.assoc, hη,
      Category.comp_id]
  refine ⟨a (IsLocalRing.closedPoint Ω₀), ?_, ?_⟩
  · rw [isGenericPoint_def]
    ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    rw [← specializes_iff_mem_closure]
    have hid : (a (IsLocalRing.closedPoint Ω₀)).asIdeal = ⊥ := by
      show Ideal.comap ψ₁ (IsLocalRing.closedPoint Ω₀).asIdeal = ⊥
      have : (IsLocalRing.closedPoint Ω₀).asIdeal = ⊥ := IsLocalRing.maximalIdeal_eq_bot
      rw [this]; exact Ideal.comap_bot_of_injective ψ₁ hψ₁
    exact (AffineSpace.spec_le_iff _ x (a (IsLocalRing.closedPoint Ω₀))).mpr (by rw [hid]; exact bot_le)
  · refine finite_preimage_of_finite_lifts (kerHom Tr.τsch) a ?_
    have hs : ∀ s : {s : Spec (CommRingCat.of Ω₀) ⟶ kerScheme Tr.τsch // s ≫ kerHom Tr.τsch = a},
        (s.1 ≫ pullback.fst _ _) ≫ Tr.𝒜.hom = a := fun s => by
      rw [Category.assoc]; exact s.2
    have hs2 : ∀ s : {s : Spec (CommRingCat.of Ω₀) ⟶ kerScheme Tr.τsch // s ≫ kerHom Tr.τsch = a},
        s.1 ≫ pullback.snd Tr.τsch.left η[Tr.𝒥].left = a := fun s => by rw [hsnd]; exact s.2
    have hY : ∀ s : {s : Spec (CommRingCat.of Ω₀) ⟶ kerScheme Tr.τsch // s ≫ kerHom Tr.τsch = a},
        (Over.homMk (s.1 ≫ pullback.fst _ _) (hs s) : PtsAt Tr.𝒜 ψ₁) ≫ Tr.τsch = 1 := by
      intro s
      apply Over.OverMorphism.ext
      have hw := Over.w (SemiCartesianMonoidalCategory.toUnit
        (Over.mk a : Over (Spec (CommRingCat.of (A1 f Tr.k₁)))))
      have hw' : (SemiCartesianMonoidalCategory.toUnit
        (Over.mk a : Over (Spec (CommRingCat.of (A1 f Tr.k₁))))).left = a := by
        simpa using hw
      simp only [Hom.one_def, Over.comp_left, Over.homMk_left, hw']
      rw [Category.assoc, pullback.condition, ← Category.assoc, hs2 s]
      exact congrArg (· ≫ Over.Hom.left η[Tr.𝒥]) hw'.symm
    refine Finite.of_injective (fun s => (⟨Over.homMk (s.1 ≫ pullback.fst _ _) (hs s), hY s⟩ :
        {y : PtsAt Tr.𝒜 ψ₁ // y ≫ Tr.τsch = 1})) ?_
    intro s s' h
    apply Subtype.ext
    have h1 := congrArg (fun y : {y : PtsAt Tr.𝒜 ψ₁ // y ≫ Tr.τsch = 1} => y.1.left) h
    simp only [Over.homMk_left] at h1
    exact pullback.hom_ext h1 ((hs2 s).trans (hs2 s').symm)

/-- (3)+(4) from a pair `P'` over `L ⊇ Tr.k₁` identified with `Tr` by `e'`. -/
theorem genericKernelFinite_of_pair {k : Type u} [Field k] (h : k[X]) (hh0 : h ≠ 0)
    (J'' : Over (Spec (CommRingCat.of (Localization.Away h)))) [GrpObj J'']
    (Tr : TraceData h J'') (L : Type u) [Field L] [Algebra k L] (ι₀ : Tr.k₁ →ₐ[k] L)
    (B' : Over (Spec (CommRingCat.of L))) [GrpObj B']
    (P' : PtsPairData k (Localization.Away h) J'' L B')
    (e' : ∀ {R : Type u} [CommRing R] (θ : L →+* R),
      PtsAt Tr.B (θ.comp ι₀.toRingHom) ≃* PtsAt B' θ)
    (he' : ∀ {R : Type u} [CommRing R] (θ : L →+* R) (ψ : Localization.Away h →+* R)
      (hh : θ.comp (algebraMap k L) = ψ.comp (algebraMap k (Localization.Away h)))
      (x : PtsAt Tr.B (θ.comp ι₀.toRingHom)),
      P'.τ θ ψ hh (e' θ x) =
        Tr.τ (θ.comp ι₀.toRingHom) ψ (by rw [RingHom.comp_assoc]
                                         exact (by simpa [RingHom.comp_assoc] using hh)) x)
    (hP : PairGenericKernelFinite P') : GenericKernelFinite Tr := by
  obtain ⟨Ω₀, _, hΩ, θ, ψ, hc, hψ, hfin⟩ := hP
  have hcomp : (θ.comp ι₀.toRingHom).comp (algebraMap k Tr.k₁) =
      ψ.comp (algebraMap k (Localization.Away h)) := by
    rw [RingHom.comp_assoc]
    have : ι₀.toRingHom.comp (algebraMap k Tr.k₁) = algebraMap k L := ι₀.comp_algebraMap
    rw [this]; exact hc
  haveI : Algebra.IsAlgebraic k Tr.k₁ := by
    haveI := Tr.fin
    exact Algebra.IsAlgebraic.of_finite k Tr.k₁
  have hθι : Function.Injective (θ.comp ι₀.toRingHom) := (θ.injective).comp ι₀.toRingHom.injective
  have hψ₁ := lift1_injective_of_algebraic h Tr.k₁ (θ.comp ι₀.toRingHom) ψ hcomp hψ hθι
  refine genericKernelFinite_of_pts Tr hh0 Ω₀ (lift1 h Tr.k₁ (θ.comp ι₀.toRingHom) ψ hcomp) hψ₁ ?_
  set θ' := θ.comp ι₀.toRingHom with hθ'
  set ψ₁ := lift1 h Tr.k₁ θ' ψ hcomp with hψ₁def
  refine Finite.of_injective (fun y : {y : PtsAt Tr.𝒜 ψ₁ // y ≫ Tr.τsch = 1} =>
    (⟨e' θ (Tr.eA θ' ψ₁ (lift1_comp_ιk h Tr.k₁ θ' ψ hcomp) y.1), ?_⟩ :
      {x : PtsAt B' θ // P'.τ θ ψ hc x = 1})) ?_
  · rw [he' θ ψ hc]
    have h1 : Tr.τ θ' ψ hcomp (Tr.eA θ' ψ₁ (lift1_comp_ιk h Tr.k₁ θ' ψ hcomp) y.1) = 1 := by
      simp only [TraceData.τ, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      erw [MulEquiv.symm_apply_apply]
      change Tr.eJ _ _ _ (y.1 ≫ Tr.τsch) = 1
      rw [y.2]; exact map_one _
    exact h1
  · intro y y' hyy
    apply Subtype.ext
    have := congrArg Subtype.val hyy
    exact (Tr.eA θ' ψ₁ (lift1_comp_ιk h Tr.k₁ θ' ψ hcomp)).injective ((e' θ).injective this)

end KLOS.Descent

end
