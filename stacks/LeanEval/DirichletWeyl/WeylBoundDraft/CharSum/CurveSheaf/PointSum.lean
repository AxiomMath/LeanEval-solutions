module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.CurveSheaf.Rep
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.PointSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.CurveSum
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPointDegree
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveLineDivisorDegree.ResidueDegree

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Curve Kummer sheaf, elementary part: `C°_x(𝔽_{p^{Nn}})` grouped by closed points

Curve transposition of `Sheaf/PointSum.lean` over the base field `k = 𝔽_{p^N}`: the `k`-algebra maps
`A_x → K` (`K = 𝔽_{p^{Nn}}` a `k`-algebra via `φ n`) are the points `w ∈ K` with
`w (w-1) (x w - 1) ≠ 0`, and `curveSum` is the sum over them.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology
  DirichletWeylBound.CharSum.Assembly

namespace DirichletWeylBound.CharSum.Curve

variable {p : ℕ} [Fact p.Prime] {N : ℕ} [NeZero N]

section AlgHom

variable (x : GaloisField p N) (K : Type*) [Field K] [Algebra (GaloisField p N) K]

theorem algebraMap_C (x : GaloisField p N) :
    algebraMap (GaloisField p N)[X] (curveRing x) (Polynomial.C x) =
      algebraMap (GaloisField p N) (curveRing x) x := by
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

theorem alg_C (φ : curveRing x →ₐ[GaloisField p N] K) :
    φ (algebraMap (GaloisField p N)[X] (curveRing x) (Polynomial.C x)) =
      algebraMap (GaloisField p N) K x := by
  rw [algebraMap_C, φ.commutes]

/-- `k`-algebra maps `A_x → K` are the points `w ∈ K` with `w (w-1) (x w - 1) ≠ 0`. -/
def algHomEquiv :
    (curveRing x →ₐ[GaloisField p N] K) ≃
      {w : K // w * (w - 1) * (algebraMap (GaloisField p N) K x * w - 1) ≠ 0} where
  toFun φ := ⟨φ (algebraMap (GaloisField p N)[X] (curveRing x) Polynomial.X), by
    have hu : IsUnit (algebraMap (GaloisField p N)[X] (curveRing x) (curvePoly x)) :=
      IsLocalization.Away.algebraMap_isUnit _
    have := (hu.map φ).ne_zero
    convert this using 1
    simp [curvePoly, alg_C]⟩
  invFun w :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (curvePoly x))
      (S := curveRing x) (f := Polynomial.aeval w.1) (by
        rintro ⟨_, n, rfl⟩
        simp only [map_pow]
        have : Polynomial.aeval (R := GaloisField p N) w.1 (curvePoly x) =
            w.1 * (w.1 - 1) * (algebraMap (GaloisField p N) K x * w.1 - 1) := by
          simp [curvePoly]
        rw [this]
        exact (isUnit_iff_ne_zero.2 w.2).pow n)
  left_inv φ := by
    apply IsLocalization.algHom_ext (Submonoid.powers (curvePoly x))
    apply Polynomial.algHom_ext
    exact (IsLocalization.lift_eq _ _).trans (by simp; rfl)
  right_inv w := by
    apply Subtype.ext
    simp

theorem algHomEquiv_apply_unitElt (φ : curveRing x →ₐ[GaloisField p N] K) :
    (fun i => φ (unitElt x i)) =
      ![(algHomEquiv x K φ).1, (algHomEquiv x K φ).1 - 1,
        algebraMap (GaloisField p N) K x * (algHomEquiv x K φ).1 - 1] := by
  ext i
  fin_cases i <;> simp [algHomEquiv, unitElt, alg_C]

end AlgHom

theorem fieldToResidue_spec {k A : Type} [Field k] [CommRing A] [Algebra k A] (y : Spec (.of A))
    (r : k) :
    (fieldToResidue (Spec.map (CommRingCat.ofHom (algebraMap k A))) y).hom r =
      Stacks.Chow.specEvaluation (.of A) y (algebraMap k A r) := by
  have hbridge : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap k A))).appTop ≫
      (Spec (.of A)).Γevaluation y =
      fieldToResidue (Spec.map (CommRingCat.ofHom (algebraMap k A))) y := by
    simp only [fieldToResidue, fieldToStalk, Scheme.Γevaluation, Scheme.evaluation, Category.assoc]
  rw [← hbridge]
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k A))
  rw [← Category.assoc, ← h]
  rfl

/-- The residue degree of a closed point of `C°_x` is the `k`-dimension of `A_x/𝔪_y`. -/
theorem residueDegree_eq_finrank_quotient (x : GaloisField p N)
    (y : closedPoints (curveScheme x)) :
    Stacks.EtaleCohomology.residueDegree (curveHom x) y.1 =
      Module.finrank (GaloisField p N) (curveRing x ⧸ PrimeSpectrum.asIdeal y.1) := by
  have hmax : (PrimeSpectrum.asIdeal y.1).IsMaximal :=
    PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 y.2
  let eL := Stacks.Chow.quotientEquivResidueFieldSpec (CommRingCat.of (curveRing x)) y.1
  letI : Algebra (GaloisField p N) ((curveScheme x).residueField y.1) :=
    (fieldToResidue (curveHom x) y.1).hom.toAlgebra
  symm
  refine Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl (GaloisField p N)) eL ?_
  refine RingHom.ext fun r => ?_
  show (fieldToResidue (curveHom x) y.1).hom r = eL (Ideal.Quotient.mk _ (algebraMap _ _ r))
  rw [Stacks.Chow.quotientEquivResidueFieldSpec_mk]
  exact fieldToResidue_spec y.1 r

section Fibre

variable {x : GaloisField p N} {M : ℕ} [NeZero M] [Algebra (GaloisField p N) (GaloisField p M)]

theorem ker_algHom_isMaximal (φ : curveRing x →ₐ[GaloisField p N] GaloisField p M) :
    (RingHom.ker (φ : curveRing x →+* GaloisField p M)).IsMaximal := by
  have hinj : Function.Injective
      ((RingHom.kerLift (φ : curveRing x →+* GaloisField p M))) :=
    RingHom.kerLift_injective _
  haveI : IsDomain (curveRing x ⧸ RingHom.ker (φ : curveRing x →+* GaloisField p M)) :=
    hinj.isDomain _
  haveI : Finite (curveRing x ⧸ RingHom.ker (φ : curveRing x →+* GaloisField p M)) :=
    Finite.of_injective _ hinj
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

/-- The closed point of `C°_x` below `φ : A_x → 𝔽_{p^M}` (the kernel of `φ`). -/
def kerPt (φ : curveRing x →ₐ[GaloisField p N] GaloisField p M) : closedPoints (curveScheme x) :=
  ⟨⟨RingHom.ker (φ : curveRing x →+* GaloisField p M), RingHom.ker_isPrime _⟩,
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 (ker_algHom_isMaximal φ)⟩

/-- The fibre of `kerPt` over `y` is the set of `k`-embeddings `A_x/𝔪_y → 𝔽_{p^M}`. -/
def kerPtFibreEquiv (y : closedPoints (curveScheme x)) :
    {φ : curveRing x →ₐ[GaloisField p N] GaloisField p M // kerPt φ = y} ≃
      ((curveRing x ⧸ PrimeSpectrum.asIdeal y.1) →ₐ[GaloisField p N] GaloisField p M) := by
  have hmax : (PrimeSpectrum.asIdeal y.1).IsMaximal :=
    PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 y.2
  letI : Field (curveRing x ⧸ PrimeSpectrum.asIdeal y.1) :=
    Ideal.Quotient.field (PrimeSpectrum.asIdeal y.1)
  have hker : ∀ φ : curveRing x →ₐ[GaloisField p N] GaloisField p M,
      kerPt φ = y → RingHom.ker (φ : curveRing x →+* GaloisField p M) =
        PrimeSpectrum.asIdeal y.1 := fun φ h => by
    have := congrArg (fun z : closedPoints (curveScheme x) => PrimeSpectrum.asIdeal z.1) h
    exact this
  exact
  { toFun := fun φ => Ideal.Quotient.liftₐ _ φ.1 (fun a ha => by
      rw [← hker φ.1 φ.2] at ha
      exact ha)
    invFun := fun ψ => ⟨ψ.comp (Ideal.Quotient.mkₐ (GaloisField p N) _), by
      apply Subtype.ext
      apply PrimeSpectrum.ext
      show RingHom.ker _ = _
      ext a
      rw [RingHom.mem_ker]
      show ψ (Ideal.Quotient.mk _ a) = 0 ↔ _
      rw [map_eq_zero_iff ψ ψ.injective, Ideal.Quotient.eq_zero_iff_mem]⟩
    left_inv := fun φ => Subtype.ext (Ideal.Quotient.liftₐ_comp _ _ _)
    right_inv := fun ψ => Ideal.Quotient.algHom_ext _ (Ideal.Quotient.liftₐ_comp _ _ _) }

theorem natCard_kerPt_fibre {n : ℕ} (hK : Module.finrank (GaloisField p N) (GaloisField p M) = n)
    (y : closedPoints (curveScheme x)) :
    Nat.card {φ : curveRing x →ₐ[GaloisField p N] GaloisField p M // kerPt φ = y} =
      if Stacks.EtaleCohomology.residueDegree (curveHom x) y.1 ∣ n then
        Stacks.EtaleCohomology.residueDegree (curveHom x) y.1 else 0 := by
  have hmax : (PrimeSpectrum.asIdeal y.1).IsMaximal :=
    PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 y.2
  letI : Field (curveRing x ⧸ PrimeSpectrum.asIdeal y.1) :=
    Ideal.Quotient.field (PrimeSpectrum.asIdeal y.1)
  rw [Nat.card_congr (kerPtFibreEquiv y), residueDegree_eq_finrank_quotient]
  split_ifs with h
  · exact FiniteField.natCard_algHom_of_finrank_dvd (by rw [hK]; exact h)
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun φ => h (hK ▸ FiniteField.nonempty_algHom_iff_finrank_dvd.1 ⟨φ⟩)⟩

theorem finrank_zmod_eq_mul {n : ℕ} [IsScalarTower (ZMod p) (GaloisField p N) (GaloisField p M)]
    (hK : Module.finrank (GaloisField p N) (GaloisField p M) = n) : M = N * n := by
  have h := Module.finrank_mul_finrank (ZMod p) (GaloisField p N) (GaloisField p M)
  rw [GaloisField.finrank p (NeZero.ne N), GaloisField.finrank p (NeZero.ne M), hK] at h
  exact h.symm

/-- The value of the Kummer summand at `φ` only depends on the closed point `ker φ`:
it is `frobValue ^ (n / deg)`. -/
theorem prod_liftChar_eq_frobValue_pow [IsScalarTower (ZMod p) (GaloisField p N) (GaloisField p M)]
    (cs : Fin 3 → MulChar (ZMod p) ℂ) {n : ℕ}
    (hK : Module.finrank (GaloisField p N) (GaloisField p M) = n)
    (φ : curveRing x →ₐ[GaloisField p N] GaloisField p M) :
    ∏ i, liftChar (cs i) M (φ (unitElt x i)) =
      frobValue x cs (kerPt φ) ^
        (n / Stacks.EtaleCohomology.residueDegree (curveHom x) (kerPt φ).1) := by
  have hM := finrank_zmod_eq_mul hK
  have hmax : (PrimeSpectrum.asIdeal (kerPt φ).1).IsMaximal :=
    PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 (kerPt φ).2
  letI : Field (curveRing x ⧸ PrimeSpectrum.asIdeal (kerPt φ).1) :=
    Ideal.Quotient.field (PrimeSpectrum.asIdeal (kerPt φ).1)
  set ψ := (kerPtFibreEquiv (kerPt φ) ⟨φ, rfl⟩) with hψ
  have hφ : ∀ a, φ a = ψ (Ideal.Quotient.mk _ a) := fun a => rfl
  have hfr : Module.finrank (ZMod p) (curveRing x ⧸ PrimeSpectrum.asIdeal (kerPt φ).1) =
      N * Stacks.EtaleCohomology.residueDegree (curveHom x) (kerPt φ).1 := by
    have h := Module.finrank_mul_finrank (ZMod p) (GaloisField p N)
      (curveRing x ⧸ PrimeSpectrum.asIdeal (kerPt φ).1)
    rw [GaloisField.finrank p (NeZero.ne N)] at h
    rw [residueDegree_eq_finrank_quotient]
    exact h.symm
  rw [frobValue, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hφ, Sheaf.liftChar_apply_eq_norm _ (Nat.one_le_iff_ne_zero.2 (NeZero.ne M))]
  have hn := Sheaf.norm_algHom_galoisField (Nat.one_le_iff_ne_zero.2 (NeZero.ne M))
    (ψ.restrictScalars (ZMod p)) (Ideal.Quotient.mk (PrimeSpectrum.asIdeal (kerPt φ).1)
        (unitElt x i))
  change Algebra.norm (ZMod p) (ψ _) = _ at hn
  have hdiv : M / (N * Stacks.EtaleCohomology.residueDegree (curveHom x) (kerPt φ).1) =
      n / Stacks.EtaleCohomology.residueDegree (curveHom x) (kerPt φ).1 := by
    generalize Stacks.EtaleCohomology.residueDegree (curveHom x) (kerPt φ).1 = d
    generalize hMM : M = M' at hM ⊢
    rw [hM, Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero (NeZero.ne N))]
  rw [hn, map_pow, hfr, hdiv]

end Fibre

section Main

open DirichletWeylBound.CharSum.CurveEuler

variable {x : GaloisField p N}

theorem prod_liftChar_unitFactor_eq_zero {M : ℕ} (cs : Fin 3 → MulChar (ZMod p) ℂ)
    (y w : GaloisField p M) (hx : w * (w - 1) * (y * w - 1) = 0) :
    ∏ i, liftChar (cs i) M (curveFactor y w i) = 0 := by
  have h0 : ∀ i, curveFactor y w i = 0 → ∏ i, liftChar (cs i) M (curveFactor y w i) = 0 := by
    intro i hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact MulChar.map_zero _)
  simp only [mul_eq_zero, sub_eq_zero] at hx
  rcases hx with ((h | h) | h)
  · exact h0 0 (by simp [curveFactor, h])
  · exact h0 1 (by simp [curveFactor, h])
  · exact h0 2 (by simp [curveFactor, h])

open Classical in
/-- `curveSum` is the sum over the `k`-algebra maps `A_x → 𝔽_{p^{Nn}}` (i.e. over
`C°_x(𝔽_{p^{Nn}})`). -/
theorem curveSum_eq_sum_algHom (cs : Fin 3 → MulChar (ZMod p) ℂ)
    {M : ℕ} [NeZero M] [Algebra (GaloisField p N) (GaloisField p M)]
    [Fintype (curveRing x →ₐ[GaloisField p N] GaloisField p M)] [Fintype (GaloisField p M)] :
    ∑ w : GaloisField p M, ∏ i, liftChar (cs i) M
        (curveFactor (algebraMap (GaloisField p N) (GaloisField p M) x) w i) =
      ∑ φ : curveRing x →ₐ[GaloisField p N] GaloisField p M,
        ∏ i, liftChar (cs i) M (φ (unitElt x i)) := by
  rw [← Finset.sum_filter_of_ne (p := fun w : GaloisField p M =>
    w * (w - 1) * (algebraMap (GaloisField p N) (GaloisField p M) x * w - 1) ≠ 0)
    (fun w _ hw => by
      by_contra h
      exact hw (prod_liftChar_unitFactor_eq_zero cs _ w h)),
    Finset.sum_subtype _ (p := fun w : GaloisField p M =>
      w * (w - 1) * (algebraMap (GaloisField p N) (GaloisField p M) x * w - 1) ≠ 0)
      (fun w => by simp)
      (fun w => ∏ i, liftChar (cs i) M (curveFactor
          (algebraMap (GaloisField p N) (GaloisField p M) x) w i))]
  rw [← Equiv.sum_comp (algHomEquiv x (GaloisField p M))]
  refine Finset.sum_congr rfl fun φ _ => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  have := congrFun (algHomEquiv_apply_unitElt x (GaloisField p M) φ) i
  rw [this]
  fin_cases i <;> simp [curveFactor]

open Classical in
/-- **(S2b)** the closed-point sum of the trace formula is the curve Kummer sum
`curveSum cs x φ n` over `C°_x(𝔽_{p^{Nn}})`. -/
theorem pointSum_eq_curveSum (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)
    (cs : Fin 3 → MulChar (ZMod p) ℂ) (a : closedPoints (curveScheme x) → ℚ_[ℓ])
    (ha : ∀ y, ι (a y) = frobValue x cs y) (n : ℕ) (hn : 1 ≤ n)
    (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n)) :
    ι (∑ᶠ (y : closedPoints (curveScheme x))
        (_ : Stacks.EtaleCohomology.residueDegree (curveHom x) y.1 ∣ n),
        (Stacks.EtaleCohomology.residueDegree (curveHom x) y.1 : ℚ_[ℓ]) *
          a y ^ (n / Stacks.EtaleCohomology.residueDegree (curveHom x) y.1)) =
      curveSum cs x φ n := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero (N * n) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne n)⟩
  letI : Algebra (GaloisField p N) (GaloisField p (N * n)) := (φ n hn).toAlgebra
  haveI : IsScalarTower (ZMod p) (GaloisField p N) (GaloisField p (N * n)) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      exact DFunLike.congr_fun (RingHom.ext_zmod (algebraMap (ZMod p) (GaloisField p (N * n)))
        ((φ n hn).comp (algebraMap (ZMod p) (GaloisField p N)))) r
  have hK : Module.finrank (GaloisField p N) (GaloisField p (N * n)) = n := by
    have h := Module.finrank_mul_finrank (ZMod p) (GaloisField p N) (GaloisField p (N * n))
    rw [GaloisField.finrank p (NeZero.ne N), GaloisField.finrank p (NeZero.ne (N * n))] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne N)) h
  set d : closedPoints (curveScheme x) → ℕ :=
    fun y => Stacks.EtaleCohomology.residueDegree (curveHom x) y.1 with hd
  have hfin : {y : closedPoints (curveScheme x) | d y ∣ n}.Finite :=
    (finite_setOf_closedPoints_residueDegree_le (curveHom x) n).subset
      fun y hy => Nat.le_of_dvd (by omega) hy
  haveI : Finite (curveRing x →ₐ[GaloisField p N] GaloisField p (N * n)) :=
    Finite.of_equiv _ (algHomEquiv x (GaloisField p (N * n))).symm
  letI : Fintype (curveRing x →ₐ[GaloisField p N] GaloisField p (N * n)) := Fintype.ofFinite _
  have hcs : curveSum cs x φ n = ∑ φ' : curveRing x →ₐ[GaloisField p N] GaloisField p (N * n),
      ∏ i, liftChar (cs i) (N * n) (φ' (unitElt x i)) := by
    simp only [curveSum, dif_pos hn]
    exact curveSum_eq_sum_algHom (x := x) cs
  rw [hcs]
  have hv : ∀ φ' : curveRing x →ₐ[GaloisField p N] GaloisField p (N * n),
      ∏ i, liftChar (cs i) (N * n) (φ' (unitElt x i)) = frobValue x cs (kerPt φ') ^
          (n / d (kerPt φ')) :=
    fun φ' => prod_liftChar_eq_frobValue_pow cs hK φ'
  simp_rw [hv]
  have hmaps : ∀ φ' ∈ (Finset.univ : Finset (curveRing x →ₐ[GaloisField p N] GaloisField p
      (N * n))),
      kerPt φ' ∈ hfin.toFinset := by
    intro φ' _
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    by_contra h
    have := natCard_kerPt_fibre hK (kerPt φ')
    rw [if_neg h] at this
    have h2 : Nonempty {ψ : curveRing x →ₐ[GaloisField p N] GaloisField p (N * n) //
        kerPt ψ = kerPt φ'} := ⟨⟨φ', rfl⟩⟩
    have := Nat.card_pos (α := {ψ : curveRing x →ₐ[GaloisField p N] GaloisField p (N * n) //
        kerPt ψ = kerPt φ'})
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hS : (∑ᶠ (y : closedPoints (curveScheme x)) (_ : d y ∣ n),
        (d y : ℚ_[ℓ]) * a y ^ (n / d y)) = ∑ y ∈ hfin.toFinset, (d y : ℚ_[ℓ]) * a y ^ (n / d y) :=
    finsum_mem_eq_finite_toFinset_sum (fun y => (d y : ℚ_[ℓ]) * a y ^ (n / d y)) hfin
  rw [hS, map_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hy
  have hc : (Finset.univ.filter (fun φ' : curveRing x →ₐ[GaloisField p N] GaloisField p (N * n) =>
      kerPt φ' = y)).card = d y := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_kerPt_fibre hK y, if_pos hy]
  rw [Finset.sum_congr rfl (g := fun _ => frobValue x cs y ^ (n / d y))
    (fun φ' hφ' => by rw [(Finset.mem_filter.1 hφ').2]), Finset.sum_const, hc, nsmul_eq_mul,
    map_mul, map_pow, ha, map_natCast]

end Main

end DirichletWeylBound.CharSum.Curve
