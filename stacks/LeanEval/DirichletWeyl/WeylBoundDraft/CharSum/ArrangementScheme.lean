module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RationalPointsDegreeOne
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PointCount

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The arrangement scheme `X'` over a field and its degree-one points (BLUEPRINT-CS.md §5, T1–T2)

`X' = Spec k[r,w][1/(r(r-1)w(w-1)(rw-1))]` with its structure morphism to `Spec k`.  We prove that
it is of finite type, quasi-compact, separated, affine over `Spec k`, integral (so irreducible), and
that
`X'(k) ≃ {(r,w) ∈ k² | r(r-1)w(w-1)(rw-1) ≠ 0}`; over a finite field `𝔽_q` the closed points of
residue degree `1` correspond to these (`arrangementClosedPointsDegreeOneEquiv`) and number
`(q-2)(q-3)`. The generic bridge `rationalPoints f ≃ {closed points of degree 1}` is
`Stacks.EtaleCohomology.rationalPointsEquivDegreeOne`, and the sums in `LAdicSheaf.traceFormula` are
`Stacks.EtaleCohomology.finsum_residueDegree_eq_one_eq_sum`.

**Compactification.** The trace formula needs `j : AlgebraicGeometry.CompactificationOf (Over.mk
(arrangementStructure k))`. It exists by Nagata ([Stacks, Tag 0F41]) and is packaged in the pinned
Stacks library as
`Stacks.EtaleCohomology.isCofiltered_compactificationOf` (file
`StacksFrontier/AlgebraicGeometry/EtaleCohomology/CompactificationIndependence/Independence.lean`),
which needs `CompactSpace`/`QuasiSeparatedSpace` of the base `Spec k` and `IsSeparated`,
`LocallyOfFiniteType`,
`QuasiCompact` of the structure morphism (all available here).  So
`(IsCofiltered.nonempty : Nonempty (CompactificationOf (Over.mk (arrangementStructure k))))`
provides one; nothing to prove.  (Not compiled in this file to keep its import closure light.)

Template: `Stacks/…/Trace/AffineLineOpenPointCount.lean`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace DirichletWeylBound.CharSum

variable (k : Type*) [Field k]

/-- The arrangement polynomial `r (r-1) w (w-1) (r w - 1) ∈ k[r, w]`. -/
noncomputable def arrangementPoly : MvPolynomial (Fin 2) k :=
  X 0 * (X 0 - 1) * X 1 * (X 1 - 1) * (X 0 * X 1 - 1)

theorem arrangementPoly_ne_zero : arrangementPoly k ≠ 0 := by
  intro h
  have h' := congrArg (MvPolynomial.aeval (R := k) (fun i : Fin 2 =>
    (Polynomial.X ^ (i.val + 1) : Polynomial k))) h
  simp only [arrangementPoly, map_mul, map_sub, aeval_X, map_one, map_zero] at h'
  have h1 : (Polynomial.X : Polynomial k) ^ 2 - 1 ≠ 0 := by
    simpa using Polynomial.X_pow_sub_C_ne_zero (R := k) (n := 2) (by norm_num) 1
  have h2 : (Polynomial.X : Polynomial k) ^ (0 + 1) * (Polynomial.X ^ (1 + 1)) - 1 ≠ 0 := by
    rw [← pow_add]
    simpa using Polynomial.X_pow_sub_C_ne_zero (R := k) (n := 0 + 1 + (1 + 1)) (by norm_num) 1
  have h3 : (Polynomial.X : Polynomial k) ^ (0 + 1) - 1 ≠ 0 := by
    simpa using Polynomial.X_sub_C_ne_zero (1 : k)
  have h4 : (Polynomial.X : Polynomial k) ^ (1 + 1) - 1 ≠ 0 := h1
  simp only [Fin.val_zero, Fin.val_one] at h'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    h3) (pow_ne_zero _ Polynomial.X_ne_zero)) h4) h2 h'

/-- The coordinate ring of the arrangement complement `X' = {r (r-1) w (w-1) (r w - 1) ≠ 0}`. -/
abbrev arrangementRing : Type _ := Localization.Away (arrangementPoly k)

instance : IsDomain (arrangementRing k) :=
  IsLocalization.isDomain_localization (M := Submonoid.powers (arrangementPoly k))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (arrangementPoly_ne_zero k))

instance : Algebra.FiniteType k (arrangementRing k) :=
  haveI : Algebra.FiniteType k (MvPolynomial (Fin 2) k) := inferInstance
  Algebra.FiniteType.trans (S := MvPolynomial (Fin 2) k) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (arrangementPoly k)) _)

/-! ### Smoothness of `X' → Spec k` -/

section Smooth

open Algebra

/-- The polynomial ring `R[X_i]_{i ∈ ι}` is standard smooth of relative dimension `|ι|` over `R`:
the canonical presentation has no relations. -/
instance isStandardSmoothOfRelativeDimension_mvPolynomial (R : Type*) [CommRing R]
    (ι : Type) [Finite ι] :
    Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) R (MvPolynomial ι R) where
  out := by
    refine ⟨ι, PEmpty, inferInstance, inferInstance, ?_, ?_⟩
    · refine
        { __ := (Algebra.Presentation.mk (Algebra.Generators.mvPolynomial R ι)
            (PEmpty.elim : PEmpty → MvPolynomial ι R) ?_)
          map := PEmpty.elim
          map_inj := fun a => a.elim
          jacobian_isUnit := ?_ }
      · simp only [Set.range_eq_empty, Ideal.span_empty]
        symm
        rw [Algebra.Generators.ker_eq_ker_aeval_val, ← RingHom.injective_iff_ker_eq_bot]
        intro a b h
        simpa using h
      · rw [PreSubmersivePresentation.jacobian_eq_det_aevalDifferential,
          LinearMap.det_eq_one_of_subsingleton]
        exact isUnit_one
    · simp [Algebra.Presentation.dimension]

instance : Algebra.IsStandardSmoothOfRelativeDimension 2 k (MvPolynomial (Fin 2) k) := by
  simpa using isStandardSmoothOfRelativeDimension_mvPolynomial k (Fin 2)

end Smooth

/-! ### The `k`-points of `Spec` of a `k`-algebra -/

section Spec

universe u

/-- For a `k`-algebra `A`, the sections `Spec k ⟶ Spec A` of the structure morphism are the
`k`-algebra maps `A →ₐ[k] k`. -/
noncomputable def rationalPointsSpecEquiv (k : Type u) [Field k] (A : Type u) [CommRing A]
    [Algebra k A] :
    Stacks.EtaleCohomology.rationalPoints (Spec.map (CommRingCat.ofHom (algebraMap k A))) ≃
      (A →ₐ[k] k) where
  toFun x :=
    { toRingHom := (Spec.preimage x.1).hom
      commutes' := fun r => by
        have h2 : Spec.preimage (x.1 ≫ Spec.map (CommRingCat.ofHom (algebraMap k A))) =
            CommRingCat.ofHom (algebraMap k A) ≫ Spec.preimage x.1 := by
          apply Spec.map_injective
          simp
        have h3 := congrArg (fun φ => φ.hom r) (h2.symm.trans (congrArg Spec.preimage x.2))
        simpa using h3 }
  invFun φ := ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), by
    rw [← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom φ.toRingHom = 𝟙 _ := by
      ext r; exact φ.commutes r
    rw [this, Spec.map_id]⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv φ := by
    ext a
    simp

end Spec

/-! ### Rational points of `X'` -/

section Points

variable {k}

/-- The value of the arrangement polynomial at a pair. -/
theorem eval_arrangementPoly (x : k × k) :
    MvPolynomial.aeval (R := k) ![x.1, x.2] (arrangementPoly k) =
      x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1) := by
  simp [arrangementPoly]

/-- **Rational points of `X'`.** The `k`-algebra maps `k[r,w][1/(r(r-1)w(w-1)(rw-1))] → k` are the
pairs
`(r, w) ∈ k²` with `r(r-1)w(w-1)(rw-1) ≠ 0`. -/
noncomputable def rationalPoints_equiv :
    (arrangementRing k →ₐ[k] k) ≃
      {x : k × k // x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1) ≠ 0} where
  toFun φ := ⟨(φ (algebraMap (MvPolynomial (Fin 2) k) (arrangementRing k) (X 0)),
    φ (algebraMap (MvPolynomial (Fin 2) k) (arrangementRing k) (X 1))), by
    have hu : IsUnit (algebraMap (MvPolynomial (Fin 2) k) (arrangementRing k) (arrangementPoly k))
        :=
      IsLocalization.Away.algebraMap_isUnit _
    have := (hu.map φ).ne_zero
    convert this using 1
    simp [arrangementPoly]⟩
  invFun x :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (arrangementPoly k))
      (S := arrangementRing k) (f := MvPolynomial.aeval ![x.1.1, x.1.2]) (by
        rintro ⟨_, n, rfl⟩
        simp only [map_pow]
        rw [eval_arrangementPoly]
        exact (isUnit_iff_ne_zero.2 x.2).pow n)
  left_inv φ := by
    apply IsLocalization.algHom_ext (Submonoid.powers (arrangementPoly k))
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> exact (IsLocalization.lift_eq _ _).trans (by simp; rfl)
  right_inv x := by
    apply Subtype.ext
    simp

end Points

/-! ### The scheme `X'` -/

section Scheme

universe u

variable (k : Type u) [Field k]

/-- The arrangement complement `X' = Spec k[r,w][1/(r(r-1)w(w-1)(rw-1))]`. -/
noncomputable abbrev arrangementScheme : Scheme.{u} := Spec (.of (arrangementRing k))

/-- The structure morphism `X' ⟶ Spec k`. -/
noncomputable def arrangementStructure : arrangementScheme k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (arrangementRing k)))

instance : SmoothOfRelativeDimension 2 (arrangementStructure k) := by
  rw [arrangementStructure, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)]
  refine RingHom.locally_of ?_ _ ?_
  · exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  · show RingHom.IsStandardSmoothOfRelativeDimension 2 (algebraMap k (arrangementRing k))
    rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin 2) k)
        (arrangementRing k) :=
      Algebra.IsStandardSmoothOfRelativeDimension.localization_away (arrangementPoly k)
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans (n := 2) (m := 0) k
      (MvPolynomial (Fin 2) k) (arrangementRing k)

instance : LocallyOfFiniteType (arrangementStructure k) := by
  rw [arrangementStructure, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

instance : QuasiCompact (arrangementStructure k) := by
  unfold arrangementStructure; infer_instance

instance : IsSeparated (arrangementStructure k) := by
  unfold arrangementStructure; infer_instance

instance : IsAffineHom (arrangementStructure k) := by
  unfold arrangementStructure; infer_instance

instance : IrreducibleSpace (arrangementScheme k) := by
  infer_instance

instance : IsIntegral (arrangementScheme k) := by
  infer_instance

/-- `X'(k) ≃ {(r,w) ∈ k² : r(r-1)w(w-1)(rw-1) ≠ 0}`, at the level of sections of `X' → Spec k`. -/
noncomputable def arrangementRationalPointsEquiv :
    Stacks.EtaleCohomology.rationalPoints (arrangementStructure k) ≃
      {x : k × k // x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1) ≠ 0} :=
  (rationalPointsSpecEquiv k (arrangementRing k)).trans rationalPoints_equiv

/-- **The closed points of residue degree `1` of `X'` are the `k`-points**
`{(r,w) ∈ k² : r(r-1)w(w-1)(rw-1) ≠ 0}`: the form consumed by the trace formula. -/
noncomputable def arrangementClosedPointsDegreeOneEquiv [Finite k] :
    {x : closedPoints (arrangementScheme k) //
        Stacks.EtaleCohomology.residueDegree (arrangementStructure k) x.1 = 1} ≃
      {x : k × k // x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1) ≠ 0} :=
  (Stacks.EtaleCohomology.rationalPointsEquivDegreeOne (arrangementStructure k)).symm.trans
    (arrangementRationalPointsEquiv k)

/-- `#X'(𝔽_q) = (q-2)(q-3)`, counted via closed points of residue degree `1`. -/
theorem natCard_arrangementClosedPointsDegreeOne [Fintype k] [DecidableEq k] :
    (Nat.card {x : closedPoints (arrangementScheme k) //
        Stacks.EtaleCohomology.residueDegree (arrangementStructure k) x.1 = 1} : ℤ) =
      ((Fintype.card k : ℤ) - 2) * ((Fintype.card k : ℤ) - 3) := by
  rw [Nat.card_congr (arrangementClosedPointsDegreeOneEquiv k), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  exact card_arrangement_complement

end Scheme

end DirichletWeylBound.CharSum
