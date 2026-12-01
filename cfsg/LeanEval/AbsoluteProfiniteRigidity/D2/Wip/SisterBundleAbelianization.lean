module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleMappingTorus

@[expose] public section

/-!
# The abelianization of the sister-bundle cyclic covers

Every commutative quotient of the mapping-torus model factors through the
product of its base `ℤ` and the explicit torsion lattice.  This is the
algebraic form of the abelianization calculation used in Section 7.
-/

namespace Submission.SisterBundleAbelianization

open Submission.SisterBundleCyclicCovers
open Submission.SisterBundleMappingTorus

noncomputable section

/-- Evaluate an exponent-sum vector at the two images of the free
generators. -/
def fibreLinearization {A : Type*} [AddCommGroup A]
    (q : FibreGroup →* Multiplicative A) : (Fin 2 → ℤ) →+ A where
  toFun v := v 0 • (q fibreGeneratorA).toAdd +
    v 1 • (q fibreGeneratorB).toAdd
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, add_zsmul]
    abel

/-- Every homomorphism from the rank-two free fibre to a commutative group
factors through exponent sums. -/
theorem fibreHom_eq_linearization {A : Type*} [AddCommGroup A]
    (q : FibreGroup →* Multiplicative A) :
    q = (AddMonoidHom.toMultiplicative (fibreLinearization q)).comp
      fibreExponent := by
  apply FreeGroup.ext_hom
  intro i
  apply Multiplicative.toAdd.injective
  fin_cases i <;>
    simp [fibreLinearization, fibreExponent, fibreGeneratorA,
      fibreGeneratorB]

theorem fibreHom_apply_linearization {A : Type*} [AddCommGroup A]
    (q : FibreGroup →* Multiplicative A) (x : FibreGroup) :
    (q x).toAdd = fibreLinearization q (fibreExponent x).toAdd := by
  have h := DFunLike.congr_fun (fibreHom_eq_linearization q) x
  exact congrArg Multiplicative.toAdd h

/-- Commutativity of the target forces the fibre restriction of a
mapping-torus homomorphism to be fixed by the monodromy. -/
theorem fibreRestriction_fixed {A : Type*} [AddCommGroup A]
    (d : ℕ) (q : CyclicCoverGroup d →* Multiplicative A) :
    (q.comp SemidirectProduct.inl).comp
        (sisterMonodromyAut ^ d).toMonoidHom =
      q.comp SemidirectProduct.inl := by
  apply FreeGroup.ext_hom
  intro i
  let g : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hrel := SemidirectProduct.inl_aut
    (φ := zpowersHom (MulAut FibreGroup) (sisterMonodromyAut ^ d))
    g (FreeGroup.of i)
  have haction :
      (zpowersHom (MulAut FibreGroup) (sisterMonodromyAut ^ d)) g =
        sisterMonodromyAut ^ d := by
    simp [g, zpowersHom_apply]
  rw [haction] at hrel
  have h := congrArg q hrel
  change q (SemidirectProduct.inl
      ((sisterMonodromyAut ^ d) (FreeGroup.of i))) =
    q (SemidirectProduct.inl (FreeGroup.of i))
  calc
    q (SemidirectProduct.inl
        ((sisterMonodromyAut ^ d) (FreeGroup.of i))) =
        q (SemidirectProduct.inr g) *
          q (SemidirectProduct.inl (FreeGroup.of i)) *
            (q (SemidirectProduct.inr g))⁻¹ := by
      simpa only [MonoidHom.map_mul, MonoidHom.map_inv] using h
    _ = q (SemidirectProduct.inl (FreeGroup.of i)) *
          q (SemidirectProduct.inr g) *
            (q (SemidirectProduct.inr g))⁻¹ := by
      rw [mul_comm (q (SemidirectProduct.inr g))]
    _ = q (SemidirectProduct.inl (FreeGroup.of i)) := by
      rw [mul_inv_cancel_right]

theorem fibreLinearization_monodromy_fixed
    {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A) (v : Fin 2 → ℤ) :
    fibreLinearization (q.comp SemidirectProduct.inl)
        (Matrix.toLin' (sisterMonodromy ^ d) v) =
      fibreLinearization (q.comp SemidirectProduct.inl) v := by
  let qF : FibreGroup →* Multiplicative A :=
    q.comp SemidirectProduct.inl
  let x : FibreGroup := fibreWord v
  have hleft := fibreHom_apply_linearization qF
    ((sisterMonodromyAut ^ d) x)
  have hright := fibreHom_apply_linearization qF x
  have hfix := DFunLike.congr_fun (fibreRestriction_fixed d q) x
  change qF ((sisterMonodromyAut ^ d) x) = qF x at hfix
  rw [fibreExponent_sisterMonodromyAut_pow_apply,
    fibreExponent_fibreWord] at hleft
  rw [fibreExponent_fibreWord] at hright
  have hfixAdd :
      (qF ((sisterMonodromyAut ^ d) x)).toAdd = (qF x).toAdd :=
    congrArg Multiplicative.toAdd hfix
  exact Eq.trans (Eq.trans hleft.symm hfixAdd) hright

/-- The evident map from a cyclic cover to the product of its torsion
lattice quotient and its infinite-cyclic base. -/
def cyclicCoverAbelianHom (d : ℕ) :
    CyclicCoverGroup d →* TorsionQuotient d × Multiplicative ℤ :=
  (cyclicCoverTorsionHom d).prod SemidirectProduct.rightHom

theorem cyclicCoverAbelianHom_surjective (d : ℕ) :
    Function.Surjective (cyclicCoverAbelianHom d) := by
  rintro ⟨t, z⟩
  obtain ⟨x, hx⟩ := fibreTorsionQuotientHom_surjective d t
  refine ⟨SemidirectProduct.inl x * SemidirectProduct.inr z, ?_⟩
  apply Prod.ext
  · simp [cyclicCoverAbelianHom, cyclicCoverTorsionHom, hx]
  · simp [cyclicCoverAbelianHom]

theorem monodromySub_range_le_fibreLinearization_ker
    {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A) :
    (Matrix.toLin' (sisterMonodromy ^ d - 1)).range ≤
      (fibreLinearization
        (q.comp SemidirectProduct.inl)).toIntLinearMap.ker := by
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker]
  change fibreLinearization (q.comp SemidirectProduct.inl)
    (Matrix.toLin' (sisterMonodromy ^ d - 1) v) = 0
  rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    map_sub]
  change fibreLinearization (q.comp SemidirectProduct.inl)
      (Matrix.toLin' (sisterMonodromy ^ d) v) -
    fibreLinearization (q.comp SemidirectProduct.inl) v = 0
  rw [fibreLinearization_monodromy_fixed d q, sub_self]

theorem monodromyAddSubgroup_le_fibreLinearization_ker
    {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A) :
    (Matrix.toLin' (sisterMonodromy ^ d - 1)).range.toAddSubgroup ≤
      (fibreLinearization (q.comp SemidirectProduct.inl)).ker := by
  intro v hv
  change fibreLinearization (q.comp SemidirectProduct.inl) v = 0
  exact LinearMap.mem_ker.mp
    (monodromySub_range_le_fibreLinearization_ker d q hv)

theorem fibreLinearization_eq_of_quotientRel
    {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A)
    (v w : Fin 2 → ℤ)
    (hvw : (Matrix.toLin' (sisterMonodromy ^ d - 1)).range.quotientRel
      v w) :
    fibreLinearization (q.comp SemidirectProduct.inl) v =
      fibreLinearization (q.comp SemidirectProduct.inl) w := by
  have hvw' : v - w ∈
      (Matrix.toLin' (sisterMonodromy ^ d - 1)).range :=
    (Submodule.quotientRel_def _).mp hvw
  have hzero :=
    monodromySub_range_le_fibreLinearization_ker d q hvw'
  rw [LinearMap.mem_ker] at hzero
  change fibreLinearization (q.comp SemidirectProduct.inl) (v - w) = 0
    at hzero
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

def fibreTorsionAddFun {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A) :
    TorsionLattice d → A :=
  Quotient.lift (fibreLinearization (q.comp SemidirectProduct.inl))
    (fibreLinearization_eq_of_quotientRel d q)

@[simp] theorem fibreTorsionAddFun_mk
    {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A) (v : Fin 2 → ℤ) :
    fibreTorsionAddFun d q (Submodule.Quotient.mk v) =
      fibreLinearization (q.comp SemidirectProduct.inl) v := rfl

theorem fibreTorsionAddFun_zero
    {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A) :
    fibreTorsionAddFun d q 0 = 0 := by
  change fibreTorsionAddFun d q (Submodule.Quotient.mk 0) = 0
  rw [fibreTorsionAddFun_mk, map_zero]

theorem fibreTorsionAddFun_add
    {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A)
    (x y : TorsionLattice d) :
    fibreTorsionAddFun d q (x + y) =
      fibreTorsionAddFun d q x + fibreTorsionAddFun d q y := by
  refine Quotient.inductionOn x ?_
  intro vx
  refine Quotient.inductionOn y ?_
  intro vy
  exact map_add (fibreLinearization (q.comp SemidirectProduct.inl)) vx vy

/-- Additive form of the fibre factor, separated out so that constructing
the quotient homomorphism does not ask the elaborator to unfold the
multiplicative wrappers simultaneously. -/
def fibreTorsionAddFactor {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A) :
    TorsionLattice d →+ A where
  toFun := fibreTorsionAddFun d q
  map_zero' := fibreTorsionAddFun_zero d q
  map_add' := fibreTorsionAddFun_add d q

/-- The fibre restriction of a commutative-target homomorphism descends to
the explicit torsion lattice. -/
def fibreTorsionFactor {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A) :
    TorsionQuotient d →* Multiplicative A :=
  AddMonoidHom.toMultiplicative (fibreTorsionAddFactor d q)

theorem fibreTorsionFactor_comp_fibreTorsionQuotientHom
    {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A) :
    (fibreTorsionFactor d q).comp (fibreTorsionQuotientHom d) =
      q.comp SemidirectProduct.inl := by
  apply FreeGroup.ext_hom
  intro i
  apply Multiplicative.toAdd.injective
  change (fibreTorsionAddFactor d q
      (Submodule.Quotient.mk
        (fibreExponent (FreeGroup.of i)).toAdd)) =
      (q (SemidirectProduct.inl (FreeGroup.of i))).toAdd
  change fibreTorsionAddFun d q
      (Submodule.Quotient.mk
        (fibreExponent (FreeGroup.of i)).toAdd) =
    (q (SemidirectProduct.inl (FreeGroup.of i))).toAdd
  rw [fibreTorsionAddFun_mk]
  exact (fibreHom_apply_linearization
    (q.comp SemidirectProduct.inl) (FreeGroup.of i)).symm

/-- The factor map from the torsion-lattice/base product to an arbitrary
commutative target. -/
def cyclicCoverAbelianFactor {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A) :
    TorsionQuotient d × Multiplicative ℤ →* Multiplicative A :=
  (fibreTorsionFactor d q).coprod (q.comp SemidirectProduct.inr)

/-- Every commutative quotient of a cyclic-cover group factors through its
torsion lattice times its infinite-cyclic base. -/
theorem cyclicCoverAbelianFactor_comp
    {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A) :
    (cyclicCoverAbelianFactor d q).comp (cyclicCoverAbelianHom d) = q := by
  apply SemidirectProduct.hom_ext
  · rw [← fibreTorsionFactor_comp_fibreTorsionQuotientHom d q]
    ext x
    simp [cyclicCoverAbelianFactor, cyclicCoverAbelianHom,
      cyclicCoverTorsionHom]
  · ext z
    simp [cyclicCoverAbelianFactor, cyclicCoverAbelianHom,
      cyclicCoverTorsionHom]

/-- Cancel an additive wrapper followed by a multiplicative wrapper. -/
def multiplicativeAdditiveEquiv (Q : Type*) [Group Q] :
    Multiplicative (Additive Q) ≃* Q where
  toFun x := x.toAdd.toMul
  invFun x := Multiplicative.ofAdd (Additive.ofMul x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Regard a homomorphism to a commutative group as one to a multiplicative
wrapper of an additive group, so that the additive linearization applies. -/
def wrapCommGroupHom {G Q : Type*} [Group G] [CommGroup Q]
    (q : G →* Q) : G →* Multiplicative (Additive Q) :=
  (multiplicativeAdditiveEquiv Q).symm.toMonoidHom.comp q

/-- Universal factorization with an arbitrary commutative-group target. -/
def cyclicCoverCommFactor {Q : Type*} [CommGroup Q] (d : ℕ)
    (q : CyclicCoverGroup d →* Q) :
    TorsionQuotient d × Multiplicative ℤ →* Q :=
  (multiplicativeAdditiveEquiv Q).toMonoidHom.comp
    (cyclicCoverAbelianFactor d (wrapCommGroupHom q))

theorem cyclicCoverCommFactor_comp
    {Q : Type*} [CommGroup Q] (d : ℕ)
    (q : CyclicCoverGroup d →* Q) :
    (cyclicCoverCommFactor d q).comp (cyclicCoverAbelianHom d) = q := by
  ext x
  change multiplicativeAdditiveEquiv Q
      (cyclicCoverAbelianFactor d (wrapCommGroupHom q)
        (cyclicCoverAbelianHom d x)) = q x
  rw [show cyclicCoverAbelianFactor d (wrapCommGroupHom q)
      (cyclicCoverAbelianHom d x) = wrapCommGroupHom q x by
        exact DFunLike.congr_fun
          (cyclicCoverAbelianFactor_comp d (wrapCommGroupHom q)) x]
  rfl

/-- The canonical map induced on the abelianization. -/
def cyclicCoverAbelianizationHom (d : ℕ) :
    Abelianization (CyclicCoverGroup d) →*
      TorsionQuotient d × Multiplicative ℤ :=
  Abelianization.lift (cyclicCoverAbelianHom d)

/-- The universal factor for the canonical abelianization map. -/
def cyclicCoverAbelianizationInv (d : ℕ) :
    TorsionQuotient d × Multiplicative ℤ →*
      Abelianization (CyclicCoverGroup d) :=
  cyclicCoverCommFactor d Abelianization.of

theorem cyclicCoverAbelianizationInv_comp_hom (d : ℕ) :
    (cyclicCoverAbelianizationInv d).comp
        (cyclicCoverAbelianizationHom d) =
      MonoidHom.id (Abelianization (CyclicCoverGroup d)) := by
  apply Abelianization.hom_ext
  ext x
  change cyclicCoverAbelianizationInv d
      (cyclicCoverAbelianizationHom d (Abelianization.of x)) =
    Abelianization.of x
  rw [cyclicCoverAbelianizationHom, Abelianization.lift_apply_of]
  exact DFunLike.congr_fun
    (cyclicCoverCommFactor_comp d Abelianization.of) x

theorem cyclicCoverAbelianizationHom_comp_inv (d : ℕ) :
    (cyclicCoverAbelianizationHom d).comp
        (cyclicCoverAbelianizationInv d) =
      MonoidHom.id (TorsionQuotient d × Multiplicative ℤ) := by
  apply DFunLike.ext _ _
  intro y
  obtain ⟨x, rfl⟩ := cyclicCoverAbelianHom_surjective d y
  change cyclicCoverAbelianizationHom d
      (cyclicCoverAbelianizationInv d (cyclicCoverAbelianHom d x)) =
    cyclicCoverAbelianHom d x
  rw [show cyclicCoverAbelianizationInv d (cyclicCoverAbelianHom d x) =
      Abelianization.of x by
        exact DFunLike.congr_fun
          (cyclicCoverCommFactor_comp d Abelianization.of) x]
  exact Abelianization.lift_apply_of (cyclicCoverAbelianHom d) x

/-- The abelianization is exactly the torsion lattice times the base
infinite-cyclic factor. -/
def cyclicCoverAbelianizationEquiv (d : ℕ) :
    Abelianization (CyclicCoverGroup d) ≃*
      TorsionQuotient d × Multiplicative ℤ where
  toFun := cyclicCoverAbelianizationHom d
  invFun := cyclicCoverAbelianizationInv d
  left_inv x := DFunLike.congr_fun
    (cyclicCoverAbelianizationInv_comp_hom d) x
  right_inv x := DFunLike.congr_fun
    (cyclicCoverAbelianizationHom_comp_inv d) x
  map_mul' := map_mul (cyclicCoverAbelianizationHom d)

/-- Surjectivity of the original commutative quotient is inherited by the
factor map. -/
theorem cyclicCoverAbelianFactor_surjective
    {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A)
    (hq : Function.Surjective q) :
    Function.Surjective (cyclicCoverAbelianFactor d q) := by
  rw [← cyclicCoverAbelianFactor_comp d q] at hq
  exact Function.Surjective.of_comp hq

end

end Submission.SisterBundleAbelianization
