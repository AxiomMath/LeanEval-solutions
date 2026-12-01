module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClassPullback
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassBijective
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassSurjective
public import StacksFrontier.AlgebraicGeometry.Curves.LinearSystemScheme.WeilDivisorClass
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierPullbackCorollaries
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk
public import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.StalkPrimes

set_option maxSynthPendingDepth 3

/-!
# Helpers for `KLOS.Lsim.core_pullback`

Stalks of the ideal sheaf of a prime divisor, the comparison of local intersection multiplicities
with orders of vanishing, and the comparison of the two pullback maps on Picard groups.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup

/-- The two pullback maps on Picard groups of schemes agree. -/
theorem pullbackPicardHom_eq_schemePullbackClass {X Y : Scheme.{u}} (g : X ⟶ Y)
    (y : Y.picardGroup) :
    Stacks.SheafOfModules.pullbackPicardHom g y = Stacks.Picard.schemePullbackClass g y := by
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf y
  exact (Stacks.SheafOfModules.pullbackPicardHom_picardClass g L hL).trans
    (Stacks.Picard.pullbackClass_classOf _ L hL).symm

/-! ### Stalks of ideal sheaves -/

/-- The stalk of a finite product of powers of ideal sheaves. -/
theorem stalk_finsetProd_pow {X : Scheme.{u}} {ι : Type*} (T : Finset ι)
    (I : ι → X.IdealSheafData) (n : ι → ℕ) (x : X) :
    IdealSheafData.stalk (∏ i ∈ T, I i ^ n i) x = ∏ i ∈ T, IdealSheafData.stalk (I i) x ^ n i := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top,
      (IdealSheafData.stalk_eq_top_iff_notMem_support _ x).mpr]
    show x ∉ (((⊤ : X.IdealSheafData).support : TopologicalSpace.Closeds X) : Set X)
    simp
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, IdealSheafData.stalk_mul,
      IdealSheafData.stalk_pow, ih]

/-- The stalk at `p` of the reduced closure of a point `x ⤳ p` is the preimage of the maximal
ideal of `𝒪_{X,x}`. -/
theorem stalk_vanishingIdeal_closure_of_specializes {X : Scheme.{u}} {x p : X} (h : x ⤳ p) :
    IdealSheafData.stalk
        (Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure ({x} : Set X))) p =
      KLOS.divisorIdealAt p x h := by
  obtain ⟨q, rfl⟩ : x ∈ Set.range (X.fromSpecStalk p) := by
    rw [X.range_fromSpecStalk]; exact h
  refine (Stacks.Chow.idealStalk_vanishingIdeal_closure_fromSpecStalk p q).trans ?_
  letI : Algebra (X.presheaf.stalk p) (X.presheaf.stalk (X.fromSpecStalk p q)) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  haveI : q.asIdeal.IsPrime := q.isPrime
  have := Stacks.Chow.isLocalization_stalk_of_specializes h q rfl
  exact (IsLocalization.AtPrime.comap_maximalIdeal
    (X.presheaf.stalk (X.fromSpecStalk p q)) q.asIdeal).symm

theorem PrimeDivisor.stalk_idealSheaf_eq_divisorIdealAt {X : Scheme.{u}} (b : PrimeDivisor X)
    {p : X} (h : b.genericPoint ⤳ p) :
    IdealSheafData.stalk b.idealSheaf p = KLOS.divisorIdealAt p b.genericPoint h := by
  have := b.integral
  rw [show b.idealSheaf = Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure ({b.genericPoint} : Set X)) from
    (Stacks.Chow.integralComponentAt_genericPointOf b.idealSheaf b.integral).symm]
  exact stalk_vanishingIdeal_closure_of_specializes h

theorem PrimeDivisor.stalk_idealSheaf_eq_top {X : Scheme.{u}} (b : PrimeDivisor X)
    {p : X} (h : ¬ b.genericPoint ⤳ p) :
    IdealSheafData.stalk b.idealSheaf p = ⊤ := by
  refine (IdealSheafData.stalk_eq_top_iff_notMem_support _ p).mpr fun hp => h ?_
  have hp' : p ∈ b.support := hp
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hp'
  exact specializes_iff_mem_closure.mpr hp'

/-! ### Lengths along a surjection -/

theorem length_quotient_sup_ker {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : Function.Surjective φ) (I : Ideal A) :
    Module.length A (A ⧸ (I ⊔ RingHom.ker φ)) = Module.length B (B ⧸ I.map φ) := by
  have hle : I ⊔ RingHom.ker φ ≤ (I.map φ).comap φ := by
    rw [Ideal.comap_map_of_surjective _ hφ, RingHom.ker_eq_comap_bot]
  have hge : (I.map φ).comap φ ≤ I ⊔ RingHom.ker φ := by
    rw [Ideal.comap_map_of_surjective _ hφ, RingHom.ker_eq_comap_bot]
  let e : A ⧸ (I ⊔ RingHom.ker φ) ≃+* B ⧸ I.map φ :=
    RingEquiv.ofBijective (Ideal.quotientMap (I.map φ) φ hle)
      ⟨Ideal.quotientMap_injective' hge, Ideal.quotientMap_surjective hφ⟩
  have he : ∀ (a : A) (m : A ⧸ (I ⊔ RingHom.ker φ)), e (a • m) = φ a • e m := by
    intro a m
    obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective m
    show e (Ideal.Quotient.mk _ (a * m)) = Ideal.Quotient.mk _ (φ a) * e (Ideal.Quotient.mk _ m)
    rw [map_mul, map_mul]
    rfl
  refine Module.length_eq_of_surjective_of_addEquiv φ hφ e.symm.toAddEquiv fun a n => ?_
  obtain ⟨m, rfl⟩ := e.surjective n
  show e.symm (φ a • e m) = a • e.symm (e m)
  rw [← he, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

/-! ### Intersection multiplicities as orders of vanishing -/

variable {Y : Scheme.{u}} {C : Scheme.{u}}

theorem intersMult_eq_ord (g : C ⟶ Y) [IsClosedImmersion g] (c : C) (b : PrimeDivisor Y)
    (f : Y.presheaf.stalk (g c)) (hf : IdealSheafData.stalk b.idealSheaf (g c) = Ideal.span {f}) :
    KLOS.intersMult g c b.genericPoint = Ring.ord _ ((g.stalkMap c).hom f) := by
  by_cases h : b.genericPoint ⤳ g c
  · rw [KLOS.intersMult, dif_pos h, KLOS.locIntersectionMult,
      ← PrimeDivisor.stalk_idealSheaf_eq_divisorIdealAt b h, hf, KLOS.subschemeIdealAt,
      length_quotient_sup_ker _ (SurjectiveOnStalks.stalkMap_surjective g c), Ideal.map_span,
      Set.image_singleton]
    rfl
  · rw [KLOS.intersMult, dif_neg h]
    have hu : IsUnit f := by
      rw [← Ideal.span_singleton_eq_top, ← hf]
      exact PrimeDivisor.stalk_idealSheaf_eq_top b h
    exact (Ring.ord_of_isUnit (hu.map _)).symm

theorem stalkMap_ne_zero_of_notMem [IsIntegral C] (g : C ⟶ Y) (c : C) (b : PrimeDivisor Y)
    (hb : g (genericPoint C) ∉ closure {b.genericPoint})
    (f : Y.presheaf.stalk (g c)) (hf : IdealSheafData.stalk b.idealSheaf (g c) = Ideal.span {f}) :
    (g.stalkMap c).hom f ≠ 0 := by
  intro h0
  have hηc : genericPoint C ⤳ c := genericPoint_specializes c
  have hsp : g (genericPoint C) ⤳ g c := g.base.hom.map_specializes hηc
  have hnot : ¬ b.genericPoint ⤳ g (genericPoint C) := fun h' =>
    hb (specializes_iff_mem_closure.mp h')
  have htop := PrimeDivisor.stalk_idealSheaf_eq_top b hnot
  rw [Stacks.Chow.idealStalk_eq_map_stalkSpecializes b.idealSheaf hsp, hf, Ideal.map_span,
    Set.image_singleton, Ideal.span_singleton_eq_top] at htop
  have hu := htop.map (g.stalkMap (genericPoint C)).hom
  rw [Scheme.Hom.stalkSpecializes_stalkMap_apply g _ _ hηc f, h0, map_zero] at hu
  exact not_isUnit_zero hu

theorem ord_finsetProd_pow_toNat {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] {ι : Type*} (T : Finset ι) (x : ι → R) (n : ι → ℕ)
    (hx : ∀ i ∈ T, x i ≠ 0) :
    ((Ring.ord R (∏ i ∈ T, x i ^ n i)).toNat : ℤ) =
      ∑ i ∈ T, (n i : ℤ) * ((Ring.ord R (x i)).toNat : ℤ) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Ring.ord_one]
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hxi : x i ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero (hx i (by simp))
    have hprod : ∏ j ∈ T, x j ^ n j ∈ nonZeroDivisors R :=
      mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj =>
        pow_ne_zero _ (hx j (Finset.mem_insert_of_mem hj)))
    have ih' := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hxi)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hprod)
    rw [← hm, ENat.toNat_coe] at ih'
    rw [Ring.ord_mul R hprod, Ring.ord_pow hxi, ← hk, ← hm, ← ih',
      show n i • (k : ℕ∞) + (m : ℕ∞) = ((n i * k + m : ℕ) : ℕ∞) by push_cast; rfl,
      ENat.toNat_coe, ENat.toNat_coe]
    push_cast
    ring

/-! ### The divisor `E = ∏_{b ∈ S} I_b ^ {n_b}` -/

open Classical in
/-- The coefficient of `∑_{b ∈ S} n_b [b]` at a prime divisor `Z`. -/
theorem sum_smul_toWeilDivisor_val {X : Scheme.{u}} (S : Finset (PrimeDivisor X))
    (n : PrimeDivisor X → ℕ) (Z : PrimeDivisor X) :
    (∑ b ∈ S, (n b : ℤ) • b.toWeilDivisor : WeilDivisor X).val Z =
      ((if Z ∈ S then n Z else 0 : ℕ) : ℤ) := by
  have key : ∀ b : PrimeDivisor X, b.toWeilDivisor.val Z = if Z = b then 1 else 0 := by
    intro b
    split_ifs with h
    · subst h; exact PrimeDivisor.toWeilDivisor_val_self Z
    · exact PrimeDivisor.toWeilDivisor_val_of_ne h
  have hval : (∑ b ∈ S, (n b : ℤ) • b.toWeilDivisor : WeilDivisor X).val Z =
      ∑ b ∈ S, (n b : ℤ) * b.toWeilDivisor.val Z := by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert i T hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
  rw [hval]
  simp_rw [key, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp

open Classical in
/-- The stalk of `∏_{b ∈ S} I_b ^ {n_b}` at the generic point of a prime divisor `Z`. -/
theorem stalk_prod_idealSheaf_genericPoint {X : Scheme.{u}} [IsLocallyNoetherian X] (S : Finset (PrimeDivisor X))
    (n : PrimeDivisor X → ℕ) (Z : PrimeDivisor X) :
    IdealSheafData.stalk (∏ b ∈ S, b.idealSheaf ^ n b) Z.genericPoint =
      IsLocalRing.maximalIdeal (X.presheaf.stalk Z.genericPoint) ^
        (if Z ∈ S then n Z else 0) := by
  rw [stalk_finsetProd_pow]
  have key : ∀ b ∈ S, IdealSheafData.stalk b.idealSheaf Z.genericPoint ^ n b =
      if Z = b then IsLocalRing.maximalIdeal (X.presheaf.stalk Z.genericPoint) ^ n b
      else 1 := by
    intro b _
    split_ifs with h
    · subst h; rw [AlgebraicGeometry.PrimeDivisor.stalk_idealSheaf_genericPoint]
    · rw [AlgebraicGeometry.IdealSheafData.stalk_eq_top_of_notMem_support b.idealSheaf
        (fun hmem => h (AlgebraicGeometry.PrimeDivisor.eq_of_genericPoint_mem_support hmem)), Ideal.top_pow,
        Ideal.one_eq_top]
  rw [Finset.prod_congr rfl key, Finset.prod_ite_eq]
  split_ifs <;> simp

/-- The stalk of `∏_{b ∈ S} I_b ^ {n_b}` at a point lying on none of the `b` is the unit ideal. -/
theorem stalk_prod_idealSheaf_eq_top {X : Scheme.{u}} (S : Finset (PrimeDivisor X))
    (n : PrimeDivisor X → ℕ) (x : X) (hx : ∀ b ∈ S, x ∉ closure {b.genericPoint}) :
    IdealSheafData.stalk (∏ b ∈ S, b.idealSheaf ^ n b) x = ⊤ := by
  rw [stalk_finsetProd_pow, ← Ideal.one_eq_top]
  refine Finset.prod_eq_one fun b hb => ?_
  rw [PrimeDivisor.stalk_idealSheaf_eq_top b
      (fun h => hx b hb (specializes_iff_mem_closure.mp h)), Ideal.top_pow, Ideal.one_eq_top]

variable [IsIntegral Y] [IsLocallyNoetherian Y]

theorem isEffectiveCartierDivisor_prod_idealSheaf
    (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))
    (S : Finset (PrimeDivisor Y)) (n : PrimeDivisor Y → ℕ) :
    Stacks.Divisors.IsEffectiveCartierDivisor (∏ b ∈ S, b.idealSheaf ^ n b) :=
  isEffectiveCartierDivisor_finsetProd_pow S _ n fun b _ =>
    PrimeDivisor.isEffectiveCartierDivisor_idealSheaf hY b

theorem weilDivisorClass_prod_idealSheaf
    (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))
    (S : Finset (PrimeDivisor Y)) (n : PrimeDivisor Y → ℕ) :
    letI := isEffectiveCartierDivisor_prod_idealSheaf hY S n
    weilDivisorClassOfInvertibleSheaf Y
        (Stacks.Divisors.modulesInvertibleSheaf (∏ b ∈ S, b.idealSheaf ^ n b)) =
      ((∑ b ∈ S, (n b : ℤ) • b.toWeilDivisor : WeilDivisor Y) : weilDivisorClassGroup Y) := by
  letI := isEffectiveCartierDivisor_prod_idealSheaf hY S n
  have : IsNormal Y :=
    { stalk_isDomain := fun _ => inferInstance
      stalk_normal := fun x => by have := hY x; infer_instance }
  refine weilDivisorClassOfInvertibleSheaf_eq_of_forall_ord _ _ fun Z c hc => ?_
  have : IsDiscreteValuationRing (Y.presheaf.stalk Z.genericPoint) :=
    Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk
      (PrimeDivisor.coheight_genericPoint Z)
  rw [sum_smul_toWeilDivisor_val]
  exact (ord_algebraMap_eq_of_span_eq_maximalIdeal_pow Z.genericPoint
    (PrimeDivisor.coheight_genericPoint Z) c _
    (hc.symm.trans (stalk_prod_idealSheaf_genericPoint S n Z))).symm

theorem isPullbackDefined_prod_idealSheaf [IsIntegral C]
    (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)) (g : C ⟶ Y)
    (S : Finset (PrimeDivisor Y)) (n : PrimeDivisor Y → ℕ)
    (hS : ∀ b ∈ S, g (genericPoint C) ∉ closure {b.genericPoint}) :
    Stacks.Divisors.IsPullbackDefined g (∏ b ∈ S, b.idealSheaf ^ n b) := by
  refine Stacks.Divisors.isPullbackDefined_of_isReduced g _
    (isEffectiveCartierDivisor_prod_idealSheaf hY S n) fun ξ hξ => ?_
  rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hξ
  subst hξ
  rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support,
    ← IdealSheafData.stalk_eq_top_iff_notMem_support]
  exact stalk_prod_idealSheaf_eq_top S n _ hS

/-- The stalk of the pullback of `∏_{b ∈ S} I_b ^ {n_b}`, in terms of local equations of the
`I_b`. -/
theorem stalk_comap_prod_idealSheaf {X : Scheme.{u}} (g : C ⟶ X) (S : Finset (PrimeDivisor X))
    (n : PrimeDivisor X → ℕ) (c : C) (f : PrimeDivisor X → X.presheaf.stalk (g c))
    (hf : ∀ b, IdealSheafData.stalk b.idealSheaf (g c) = Ideal.span {f b}) :
    IdealSheafData.stalk ((∏ b ∈ S, b.idealSheaf ^ n b).comap g) c =
      Ideal.span {∏ b ∈ S, ((g.stalkMap c).hom (f b)) ^ n b} := by
  rw [IdealSheafData.stalk_comap, stalk_finsetProd_pow,
    show Ideal.map (g.stalkMap c).hom
        (∏ b ∈ S, IdealSheafData.stalk b.idealSheaf (g c) ^ n b) =
      ∏ b ∈ S, (IdealSheafData.stalk b.idealSheaf (g c) ^ n b).map (g.stalkMap c).hom from
    map_prod (Ideal.mapHom _) _ _]
  simp_rw [Ideal.map_pow, hf, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]
  rw [Ideal.prod_span_singleton]

end KLOS.Lsim

end
