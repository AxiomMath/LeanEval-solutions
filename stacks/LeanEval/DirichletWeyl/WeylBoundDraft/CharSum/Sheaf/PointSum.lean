module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.Representation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.LiftedSum
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPointDegree
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveLineDivisorDegree.ResidueDegree

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-SHEAF (S2b), elementary part: `X'(𝔽_{p^N})` grouped by closed points

`algHomEquiv`: `𝔽_p`-algebra maps `A → K` are the pairs `(r,w) ∈ K²` with `r(r-1)w(w-1)(rw-1) ≠ 0`
(generalising `rationalPoints_equiv`), and `residueDegree_eq_finrank_quotient`: the residue degree
of a closed point of `X'` is the `𝔽_p`-dimension of `A/𝔪_y`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.Sheaf

variable {p : ℕ} [Fact p.Prime]

/-- The residue degree of a closed point of `X'` is the `𝔽_p`-dimension of the quotient of the
coordinate ring by the maximal ideal. -/
theorem residueDegree_eq_finrank_quotient (y : closedPoints (arrangementScheme (ZMod p))) :
    Stacks.EtaleCohomology.residueDegree (arrangementStructure (ZMod p)) y.1 =
      Module.finrank (ZMod p) (arrangementRing (ZMod p) ⧸ PrimeSpectrum.asIdeal y.1) := by
  have hmax : (PrimeSpectrum.asIdeal y.1).IsMaximal :=
    PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 y.2
  let eL := Stacks.Chow.quotientEquivResidueFieldSpec (CommRingCat.of (arrangementRing (ZMod p)))
      y.1
  letI : Algebra (ZMod p) ((arrangementScheme (ZMod p)).residueField y.1) :=
    (fieldToResidue (arrangementStructure (ZMod p)) y.1).hom.toAlgebra
  symm
  exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl (ZMod p)) eL (RingHom.ext_zmod _ _)

section AlgHom

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- `k`-algebra maps `A → K` from the coordinate ring of `X'` are the pairs `(r,w) ∈ K²` with
`r(r-1)w(w-1)(rw-1) ≠ 0` (generalises `rationalPoints_equiv`). -/
def algHomEquiv :
    (arrangementRing k →ₐ[k] K) ≃
      {x : K × K // x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1) ≠ 0} where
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
        have : MvPolynomial.aeval (R := k) ![x.1.1, x.1.2] (arrangementPoly k) =
            x.1.1 * (x.1.1 - 1) * x.1.2 * (x.1.2 - 1) * (x.1.1 * x.1.2 - 1) := by
          simp [arrangementPoly]
        rw [this]
        exact (isUnit_iff_ne_zero.2 x.2).pow n)
  left_inv φ := by
    apply IsLocalization.algHom_ext (Submonoid.powers (arrangementPoly k))
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> exact (IsLocalization.lift_eq _ _).trans (by simp; rfl)
  right_inv x := by
    apply Subtype.ext
    simp

end AlgHom

theorem algHomEquiv_apply_unitElt {K : Type*} [Field K] [Algebra (ZMod p) K]
    (φ : arrangementRing (ZMod p) →ₐ[ZMod p] K) :
    Assembly.unitFactor (algHomEquiv (ZMod p) K φ).1 = fun i => φ (unitElt p i) := by
  ext i
  fin_cases i <;> simp [algHomEquiv, Assembly.unitFactor, unitElt]

open Assembly in
theorem prod_liftChar_unitFactor_eq_zero {N : ℕ} (cs : Fin 5 → MulChar (ZMod p) ℂ)
    (x : GaloisField p N × GaloisField p N)
    (hx : x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1) = 0) :
    ∏ i, liftChar (cs i) N (unitFactor x i) = 0 := by
  have h0 : ∀ i, unitFactor x i = 0 → ∏ i, liftChar (cs i) N (unitFactor x i) = 0 := by
    intro i hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact MulChar.map_zero _)
  simp only [mul_eq_zero, sub_eq_zero] at hx
  rcases hx with ((((h | h) | h) | h) | h)
  · exact h0 0 (by simp [unitFactor, h])
  · exact h0 1 (by simp [unitFactor, h])
  · exact h0 2 (by simp [unitFactor, h])
  · exact h0 3 (by simp [unitFactor, h])
  · exact h0 4 (by simp [unitFactor, h])

open Assembly in
/-- `kummerSum` is the sum over the `𝔽_p`-algebra maps `A → 𝔽_{p^N}` (i.e. over `X'(𝔽_{p^N})`). -/
theorem kummerSum_eq_sum_algHom (cs : Fin 5 → MulChar (ZMod p) ℂ) (N : ℕ)
    [Fintype (arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N)] :
    kummerSum cs N = ∑ φ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N,
      ∏ i, liftChar (cs i) N (φ (unitElt p i)) := by
  classical
  unfold kummerSum
  rw [← Finset.sum_filter_of_ne (p := fun x : GaloisField p N × GaloisField p N =>
    x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1) ≠ 0)
    (fun x _ hx => by
      by_contra h
      exact hx (prod_liftChar_unitFactor_eq_zero cs x h)),
    Finset.sum_subtype _ (p := fun x : GaloisField p N × GaloisField p N =>
      x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1) ≠ 0) (fun x => by simp)
      (fun x => ∏ i, liftChar (cs i) N (unitFactor x i))]
  rw [← Equiv.sum_comp (algHomEquiv (ZMod p) (GaloisField p N))]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [algHomEquiv_apply_unitElt]

/-- Norm tower in finite fields: for `σ : B →ₐ[𝔽_p] 𝔽_{p^N}`, `Nm_{𝔽_{p^N}/𝔽_p}(σ b) =
Nm_{B/𝔽_p}(b)^{N/[B:𝔽_p]}`. -/
theorem norm_algHom_galoisField {B : Type*} [Field B] [Algebra (ZMod p) B] {N : ℕ} (hN : 1 ≤ N)
    (σ : B →ₐ[ZMod p] GaloisField p N) (b : B) :
    Algebra.norm (ZMod p) (σ b) =
      (Algebra.norm (ZMod p) b) ^ (N / Module.finrank (ZMod p) B) := by
  letI : Algebra B (GaloisField p N) := σ.toRingHom.toAlgebra
  haveI : IsScalarTower (ZMod p) B (GaloisField p N) :=
    IsScalarTower.of_algebraMap_eq fun r => (σ.commutes r).symm
  have hfin : Module.Finite (ZMod p) B := by
    haveI : Finite B := Finite.of_injective σ σ.injective
    exact Module.Finite.of_finite
  have h1 : (σ b) = algebraMap B (GaloisField p N) b := rfl
  have hK : Module.finrank (ZMod p) (GaloisField p N) = N := GaloisField.finrank p (by omega)
  have h2 := Module.finrank_mul_finrank (ZMod p) B (GaloisField p N)
  rw [hK] at h2
  have hpos : 0 < Module.finrank (ZMod p) B := Module.finrank_pos
  have h3 : N / Module.finrank (ZMod p) B = Module.finrank B (GaloisField p N) := by
    refine (Nat.div_eq_of_eq_mul_left hpos ?_)
    exact h2.symm.trans (Nat.mul_comm _ _)
  rw [h3, ← Algebra.norm_norm (S := B), h1, Algebra.norm_algebraMap, map_pow]

open Assembly in
theorem liftChar_apply_eq_norm (χ : MulChar (ZMod p) ℂ) {N : ℕ} (hN : 1 ≤ N)
    (z : GaloisField p N) :
    liftChar χ N z = χ (Algebra.norm (ZMod p) z) := by
  by_cases hz : z = 0
  · subst hz
    have : Algebra.norm (ZMod p) (0 : GaloisField p N) = 0 := by
      rw [Algebra.norm_eq_zero_iff]
    rw [this, MulChar.map_zero, MulChar.map_zero]
  · exact liftChar_apply_unit χ N (Units.mk0 z hz)

section Fibre

variable {N : ℕ}

theorem ker_algHom_isMaximal (φ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N) :
    (RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p N)).IsMaximal := by
  have hinj : Function.Injective
      ((RingHom.kerLift (φ : arrangementRing (ZMod p) →+* GaloisField p N))) :=
    RingHom.kerLift_injective _
  haveI : IsDomain (arrangementRing (ZMod p) ⧸
      RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p N)) := hinj.isDomain _
  haveI : Finite (arrangementRing (ZMod p) ⧸
      RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p N)) :=
    Finite.of_injective _ hinj
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

/-- The closed point of `X'` below `φ : A → 𝔽_{p^N}` (the kernel of `φ`). -/
def kerPt (φ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N) :
    closedPoints (arrangementScheme (ZMod p)) :=
  ⟨⟨RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p N), RingHom.ker_isPrime _⟩,
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 (ker_algHom_isMaximal φ)⟩

/-- The fibre of `kerPt` over `y` is the set of `𝔽_p`-embeddings `A/𝔪_y → 𝔽_{p^N}`. -/
def kerPtFibreEquiv (y : closedPoints (arrangementScheme (ZMod p))) :
    {φ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N // kerPt φ = y} ≃
      ((arrangementRing (ZMod p) ⧸ PrimeSpectrum.asIdeal y.1) →ₐ[ZMod p] GaloisField p N) := by
  have hmax : (PrimeSpectrum.asIdeal y.1).IsMaximal :=
    PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 y.2
  letI : Field (arrangementRing (ZMod p) ⧸ PrimeSpectrum.asIdeal y.1) :=
    Ideal.Quotient.field (PrimeSpectrum.asIdeal y.1)
  have hker : ∀ φ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N,
      kerPt φ = y → RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p N) =
        PrimeSpectrum.asIdeal y.1 := fun φ h => by
    have := congrArg (fun z : closedPoints (arrangementScheme (ZMod p)) =>
      PrimeSpectrum.asIdeal z.1) h
    exact this
  exact
  { toFun := fun φ => Ideal.Quotient.liftₐ _ φ.1 (fun a ha => by
      rw [← hker φ.1 φ.2] at ha
      exact ha)
    invFun := fun ψ => ⟨ψ.comp (Ideal.Quotient.mkₐ (ZMod p) _), by
      apply Subtype.ext
      apply PrimeSpectrum.ext
      show RingHom.ker _ = _
      ext a
      rw [RingHom.mem_ker]
      show ψ (Ideal.Quotient.mk _ a) = 0 ↔ _
      rw [map_eq_zero_iff ψ ψ.injective, Ideal.Quotient.eq_zero_iff_mem]⟩
    left_inv := fun φ => Subtype.ext (Ideal.Quotient.liftₐ_comp _ _ _)
    right_inv := fun ψ => Ideal.Quotient.algHom_ext _ (Ideal.Quotient.liftₐ_comp _ _ _) }

theorem natCard_kerPt_fibre (hN : 1 ≤ N) (y : closedPoints (arrangementScheme (ZMod p))) :
    Nat.card {φ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N // kerPt φ = y} =
      if residueDegree (arrangementStructure (ZMod p)) y.1 ∣ N then
        residueDegree (arrangementStructure (ZMod p)) y.1 else 0 := by
  have hmax : (PrimeSpectrum.asIdeal y.1).IsMaximal :=
    PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 y.2
  letI : Field (arrangementRing (ZMod p) ⧸ PrimeSpectrum.asIdeal y.1) :=
    Ideal.Quotient.field (PrimeSpectrum.asIdeal y.1)
  have hK : Module.finrank (ZMod p) (GaloisField p N) = N := GaloisField.finrank p (by omega)
  rw [Nat.card_congr (kerPtFibreEquiv y), residueDegree_eq_finrank_quotient]
  split_ifs with h
  · exact FiniteField.natCard_algHom_of_finrank_dvd (by rw [hK]; exact h)
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun φ => h (hK ▸ FiniteField.nonempty_algHom_iff_finrank_dvd.1 ⟨φ⟩)⟩

/-- The value of the Kummer summand at `φ` only depends on the closed point `ker φ`:
it is `frobValue ^ (N / deg)`. -/
theorem prod_liftChar_eq_frobValue_pow (cs : Fin 5 → MulChar (ZMod p) ℂ) (hN : 1 ≤ N)
    (φ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N) :
    ∏ i, Assembly.liftChar (cs i) N (φ (unitElt p i)) =
      frobValue cs (kerPt φ) ^
        (N / residueDegree (arrangementStructure (ZMod p)) (kerPt φ).1) := by
  have hmax : (PrimeSpectrum.asIdeal (kerPt φ).1).IsMaximal :=
    PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 (kerPt φ).2
  letI : Field (arrangementRing (ZMod p) ⧸ PrimeSpectrum.asIdeal (kerPt φ).1) :=
    Ideal.Quotient.field (PrimeSpectrum.asIdeal (kerPt φ).1)
  set ψ := (kerPtFibreEquiv (kerPt φ) ⟨φ, rfl⟩) with hψ
  have hφ : ∀ a, φ a = ψ (Ideal.Quotient.mk _ a) := fun a => rfl
  rw [residueDegree_eq_finrank_quotient, frobValue, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hφ, liftChar_apply_eq_norm _ hN]
  rw [norm_algHom_galoisField hN ψ, map_pow]

open Assembly in
/-- **(S2b)** the closed-point sum of the trace formula is the Kummer sum over `X'(𝔽_{p^N})`. -/
theorem pointSum_eq_kummerSum' (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)
    (cs : Fin 5 → MulChar (ZMod p) ℂ) (a : closedPoints (arrangementScheme (ZMod p)) → ℚ_[ℓ])
    (ha : ∀ y, ι (a y) = frobValue cs y) (N : ℕ) (hN : 1 ≤ N) :
    ι (∑ᶠ (y : closedPoints (arrangementScheme (ZMod p)))
        (_ : residueDegree (arrangementStructure (ZMod p)) y.1 ∣ N),
        (residueDegree (arrangementStructure (ZMod p)) y.1 : ℚ_[ℓ]) *
          a y ^ (N / residueDegree (arrangementStructure (ZMod p)) y.1)) =
      kummerSum cs N := by
  classical
  set d : closedPoints (arrangementScheme (ZMod p)) → ℕ :=
    fun y => residueDegree (arrangementStructure (ZMod p)) y.1 with hd
  have hfin : {y : closedPoints (arrangementScheme (ZMod p)) | d y ∣ N}.Finite :=
    (finite_setOf_closedPoints_residueDegree_le (arrangementStructure (ZMod p)) N).subset
      fun y hy => Nat.le_of_dvd (by omega) hy
  haveI : Finite (arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N) :=
    Finite.of_equiv _ (algHomEquiv (ZMod p) (GaloisField p N)).symm
  letI : Fintype (arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N) := Fintype.ofFinite _
  rw [kummerSum_eq_sum_algHom]
  have hv : ∀ φ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N,
      ∏ i, liftChar (cs i) N (φ (unitElt p i)) = frobValue cs (kerPt φ) ^ (N / d (kerPt φ)) :=
    fun φ => prod_liftChar_eq_frobValue_pow cs hN φ
  simp_rw [hv]
  have hmaps : ∀ φ ∈ (Finset.univ : Finset (arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N)),
      kerPt φ ∈ hfin.toFinset := by
    intro φ _
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    by_contra h
    have := natCard_kerPt_fibre hN (kerPt φ)
    rw [if_neg h] at this
    have h2 : Nonempty {ψ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N //
        kerPt ψ = kerPt φ} := ⟨⟨φ, rfl⟩⟩
    have := Nat.card_pos (α := {ψ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N //
        kerPt ψ = kerPt φ})
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hS : (∑ᶠ (y : closedPoints (arrangementScheme (ZMod p))) (_ : d y ∣ N),
        (d y : ℚ_[ℓ]) * a y ^ (N / d y)) = ∑ y ∈ hfin.toFinset, (d y : ℚ_[ℓ]) * a y ^ (N / d y) :=
    finsum_mem_eq_finite_toFinset_sum (fun y => (d y : ℚ_[ℓ]) * a y ^ (N / d y)) hfin
  rw [hS, map_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hy
  have hc : (Finset.univ.filter (fun φ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N =>
      kerPt φ = y)).card = d y := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_kerPt_fibre hN y, if_pos hy]
  rw [Finset.sum_congr rfl (g := fun _ => frobValue cs y ^ (N / d y))
    (fun φ hφ => by rw [(Finset.mem_filter.1 hφ).2]), Finset.sum_const, hc, nsmul_eq_mul,
    map_mul, map_pow, ha, map_natCast]

end Fibre

end DirichletWeylBound.CharSum.Sheaf
