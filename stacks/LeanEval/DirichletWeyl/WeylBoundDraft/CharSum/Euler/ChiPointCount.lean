module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.EulerFromCounts
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.ArrangementScheme
public import LeanEval.DirichletWeyl.Weil.AlgebraicGeometry.EtaleCohomology.Trace.ZetaRationality
public import LeanEval.DirichletWeyl.Weil.AlgebraicGeometry.EtaleCohomology.Duality.TopDegreeFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CanonicalFrobeniusIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.AdicCompactSupportCharSeries

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-E S-C / S-E0: `χ` is the total multiplicity of the point counts; `χ(X') = 2`

(notes/CS-E3.md §2.1, §4.)  For `X` separated of finite type over `𝔽_p`-algebra `k` (`ℓ ≠ p`):

* `pointCountOfDegree_cast_eq_finsum_trace`: `#X(k_n) = ∑ᵢ (-1)ⁱ Tr(Φⁿ | Hⁱ_c(X_k̄, ℚ_ℓ))` in `ℚ_ℓ`
  for all `n ≥ 1`.  **Route**: instead of the trace formula over every `𝔽_{p^n}` (which would need
  the base-change compatibility K4 of the Frobenius), we use the `L`-function version of the trace
  formula over `k` itself: `Z_X = L(X, ℚ_ℓ) = ∏ det(1 - ΦT | Hⁱ_c)^{(-1)^{i+1}}` (Weil's
  `Weil.map_zetaSeries_eq_zetaFunction` +
  `LAdicSheaf.rationalLFunction_eq_gradedCharSeries_compactSupportFrobenius`), and the logarithmic
  derivative of the zeta series is `∑ Aₙ tⁿ` (`logDerivative_zetaSeries`).
* `chi_eq_totalMult_pointCount`: if `#X(k_n) = ∑ c_κ a_κⁿ` (`n ≥ 1`, `a_κ ≠ 0`) then
  `∑ c_κ = χ_c(X_k̄, ℚ_ℓ)` (Frobenius is invertible).
* `chi_arrangement_eq_two`: `χ(X') = 2` for the arrangement scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.SmallEtale Stacks.Frobenius Stacks.InverseSystem

universe u

namespace DirichletWeylBound.CharSum

open Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

section Chi

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ)

variable [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
  ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
    (SmallEtale.topology B S.1 S.property)
    (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
variable [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
  HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [∀ n : ℕ, HasWeakSheafify
  (SmallEtale.topology B X.1 X.property)
  (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [AlgebraicGeometry.IsNoetherian X.1] [QuasiSeparatedSpace X.1] [Fact ℓ.Prime]

variable {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- The compactly supported cohomology `Hⁱ_c(X_k̄, ℚ_ℓ)` of the constant sheaf. -/
local notation "Hc" => fun i : ℤ =>
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar
    (LAdicSheaf.constantSystem B X ℓ) i

/-- The Frobenius on `Hⁱ_c(X_k̄, ℚ_ℓ)`. -/
local notation "Φc" => fun i : ℤ =>
  ModuleCat.Hom.hom (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j
    kbar p q hcard
    (LAdicSheaf.constantSystem B X ℓ) i)

include hcard in
/-- The degrees in which `Hⁱ_c` is nonzero form a finite set. -/
theorem exists_finset_subsingleton_cohomology (hℓp : ℓ ≠ p) :
    ∃ S : Finset ℤ, ∀ i ∉ S, Subsingleton (Hc i) := by
  obtain ⟨-, hnt, -⟩ := LAdicSheaf.traceFormula B X ℓ f j kbar p q hcard hℓp
    (LAdicSheaf.constantSystem B X ℓ)
  by_cases h : ∃ i, Nontrivial (Hc i)
  · obtain ⟨i0, hi0⟩ := h
    obtain ⟨-, d0, hd0, -⟩ := hnt i0 hi0
    refine ⟨Finset.Icc 0 (2 * (d0 : ℤ)), fun i hi => ?_⟩
    by_contra hsub
    have hn : Nontrivial (Hc i) := not_subsingleton_iff_nontrivial.1 hsub
    obtain ⟨h0, d1, hd1, hle⟩ := hnt i hn
    have : d1 = d0 := by
      have := hd1.symm.trans hd0
      exact_mod_cast this
    subst this
    exact hi (Finset.mem_Icc.2 ⟨h0, hle⟩)
  · push Not at h
    exact ⟨∅, fun i _ => h i⟩

include hcard in
/-- **Point counts are traces of Frobenius** (for all `n ≥ 1`):
`#X(k_n) = ∑ᵢ (-1)ⁱ Tr(Φⁿ | Hⁱ_c(X_k̄, ℚ_ℓ))` in `ℚ_ℓ`. -/
theorem pointCountOfDegree_cast_eq_finsum_trace (hℓp : ℓ ≠ p) (S : Finset ℤ)
    (hS : ∀ i ∉ S, Subsingleton (Hc i)) (n : ℕ) [NeZero n] :
    (pointCountOfDegree f n : ℚ_[ℓ]) =
      ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) *
        LinearMap.trace ℚ_[ℓ] (Hc i) (Φc i ^ n) := by
  obtain ⟨hfin, -, -⟩ := LAdicSheaf.traceFormula B X ℓ f j kbar p q hcard hℓp
    (LAdicSheaf.constantSystem B X ℓ)
  have hZ : PowerSeries.map (algebraMap ℚ ℚ_[ℓ]) (zetaSeries f) =
      gradedCharSeries Hc Φc :=
    (Weil.map_zetaSeries_eq_zetaFunction B X ℓ f).trans
      (LAdicSheaf.rationalLFunction_eq_gradedCharSeries_compactSupportFrobenius B X ℓ f j kbar p q
        hcard hℓp (LAdicSheaf.constantSystem B X ℓ))
  have := coeff_logDerivative_gradedCharSeries Hc Φc S hS (m := n) (NeZero.ne n)
  rw [← hZ, PowerSeries.logDerivative_map _ (constantCoeff_zetaSeries f), logDerivative_zetaSeries,
    PowerSeries.coeff_map, coeff_pointCountSeries f n] at this
  rw [← this]
  simp

/-- The Euler characteristic `∑ᵢ (-1)ⁱ dim_{ℚ_ℓ} Hⁱ_c(X_k̄, ℚ_ℓ)` of the constant sheaf, as an
integer. -/
noncomputable def chiConst : ℤ :=
  ∑ᶠ i : ℤ, (if Even i then (1 : ℤ) else -1) * (Module.finrank ℚ_[ℓ] (Hc i) : ℤ)

include hcard in
/-- **`χ` is the total multiplicity of the point counts** (notes/CS-E3.md §2.1, S-C).  If
`#X(k_n) = ∑_κ c_κ a_κⁿ` for all `n ≥ 1`, with all `a_κ ≠ 0`, then `∑_κ c_κ = χ_c(X_k̄, ℚ_ℓ)`.
Uses that the Frobenius on `Hⁱ_c` is invertible (so no zero eigenvalues are lost). -/
theorem chi_eq_totalMult_pointCount (hℓp : ℓ ≠ p) (ι : ℚ_[ℓ] →+* ℂ)
    {κ : Type*} [Fintype κ] (c a : κ → ℂ) (ha : ∀ x, a x ≠ 0)
    (h : ∀ (n : ℕ) [NeZero n], (pointCountOfDegree f n : ℂ) = ∑ x, c x * a x ^ n) :
    ∑ x, c x = (chiConst B X ℓ f j kbar : ℂ) := by
  classical
  obtain ⟨hfin, -, -⟩ := LAdicSheaf.traceFormula B X ℓ f j kbar p q hcard hℓp
    (LAdicSheaf.constantSystem B X ℓ)
  have : ∀ i, FiniteDimensional ℚ_[ℓ] (Hc i) := hfin
  obtain ⟨S, hS⟩ := exists_finset_subsingleton_cohomology B X ℓ f j kbar p q hcard hℓp
  let F : ∀ i : ℤ, Hc i ≃ₗ[ℚ_[ℓ]] Hc i := fun i =>
    (asIso (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard
      (LAdicSheaf.constantSystem B X ℓ) i)).toLinearEquiv
  have hF : ∀ i, ((F i : Hc i ≃ₗ[ℚ_[ℓ]] Hc i) : Hc i →ₗ[ℚ_[ℓ]] Hc i) = Φc i := fun i => rfl
  have key := alternating_finrank_eq_sum_coeff ι S Hc F c a ha (fun n hn => by
    have : NeZero n := ⟨by omega⟩
    have h1 := pointCountOfDegree_cast_eq_finsum_trace B X ℓ f j kbar p q hcard hℓp S hS n
    have h2 := congrArg ι h1
    rw [map_natCast] at h2
    rw [← h n, h2]
    have hsupp : Function.support (fun i : ℤ => (if Even i then (1 : ℚ_[ℓ]) else -1) *
        LinearMap.trace ℚ_[ℓ] (Hc i) (Φc i ^ n)) ⊆ (S : Set ℤ) := by
      intro i hi
      by_contra hnot
      have := hS i hnot
      exact hi (by simp [Subsingleton.elim (Φc i ^ n) 0])
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hF]
    rcases Int.even_or_odd i with he | ho
    · simp [he, he.neg_one_zpow]
    · simp [Int.not_even_iff_odd.2 ho, ho.neg_one_zpow])
  rw [← key]
  unfold chiConst
  have hsupp : Function.support (fun i : ℤ => (if Even i then (1 : ℤ) else -1) *
      (Module.finrank ℚ_[ℓ] (Hc i) : ℤ)) ⊆ (S : Set ℤ) := by
    intro i hi
    by_contra hnot
    have := hS i hnot
    exact hi (by simp [Module.finrank_zero_of_subsingleton])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Int.even_or_odd i with he | ho
  · simp [he, he.neg_one_zpow]
  · simp [Int.not_even_iff_odd.2 ho, ho.neg_one_zpow]

include hcard in
/-- **`χ(Z) = 2` from the point counts** `#Z(k_n) = (qⁿ-2)(qⁿ-3)`, `q = |k|`
(`qⁿ` is `1` of the three exponentials `q^{2n} - 5 qⁿ + 6`). -/
theorem chiConst_eq_two_of_pointCount (hℓp : ℓ ≠ p)
    (hpc : ∀ (n : ℕ) [NeZero n], (pointCountOfDegree f n : ℤ) =
      ((Fintype.card k : ℤ) ^ n - 2) * ((Fintype.card k : ℤ) ^ n - 3)) :
    chiConst B X ℓ f j kbar = 2 := by
  obtain ⟨ι⟩ := Padic.nonempty_ringHom_complex ℓ
  have hq : (Fintype.card k : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h := chi_eq_totalMult_pointCount B X ℓ f j kbar p q hcard hℓp ι
    (κ := Fin 3) ![1, -5, 6] ![(Fintype.card k : ℂ) ^ 2, (Fintype.card k : ℂ), 1]
    (fun x => by fin_cases x <;> simp [hq]) (fun n _ => by
      have := congrArg (Int.cast : ℤ → ℂ) (hpc n)
      push_cast at this
      rw [this, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
      ring)
  have : (chiConst B X ℓ f j kbar : ℂ) = 2 := by
    rw [← h, Fin.sum_univ_three]
    simp
    norm_num
  exact_mod_cast this

end Chi

/-! ### Point counts of the arrangement scheme -/

section Arrangement

/-- `K`-valued points of `Spec A` over `k` are the `k`-algebra maps `A →ₐ[k] K`. -/
noncomputable def fieldValuedPointsSpecEquiv (k K A : Type u) [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] :
    fieldValuedPoints (Spec.map (CommRingCat.ofHom (algebraMap k A))) K ≃ (A →ₐ[k] K) where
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
    have : CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom φ.toRingHom =
        CommRingCat.ofHom (algebraMap k K) := by
      ext r; exact φ.commutes r
    rw [this]⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv φ := by
    ext a
    simp

variable {k : Type u} [Field k]

instance : IsNoetherianRing (arrangementRing k) :=
  Algebra.FiniteType.isNoetherianRing k _

/-- The `K`-points of the arrangement ring: `k`-algebra maps `k[r,w][1/(r(r-1)w(w-1)(rw-1))] → K`
are the pairs `(r,w) ∈ K²` with `r(r-1)w(w-1)(rw-1) ≠ 0`. -/
noncomputable def arrangementAlgHomEquiv (K : Type*) [Field K] [Algebra k K] :
    (arrangementRing k →ₐ[k] K) ≃
      {x : K × K // x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1) ≠ 0} where
  toFun φ := ⟨(φ (algebraMap (MvPolynomial (Fin 2) k) (arrangementRing k) (MvPolynomial.X 0)),
    φ (algebraMap (MvPolynomial (Fin 2) k) (arrangementRing k) (MvPolynomial.X 1))), by
    have hu : IsUnit (algebraMap (MvPolynomial (Fin 2) k) (arrangementRing k)
      (arrangementPoly k)) :=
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

/-- `#X'(K) = (q-2)(q-3)` for every finite extension `K` of `k` with `q = |K|`, in terms of
`K`-valued points of the arrangement scheme. -/
theorem natCard_fieldValuedPoints_arrangement (K : Type u) [Field K] [Algebra k K] [Finite K] :
    (Nat.card (fieldValuedPoints (arrangementStructure k) K) : ℤ) =
      ((Nat.card K : ℤ) - 2) * ((Nat.card K : ℤ) - 3) := by
  classical
  have := Fintype.ofFinite K
  unfold arrangementStructure
  rw [Nat.card_congr ((fieldValuedPointsSpecEquiv k K (arrangementRing k)).trans
    (arrangementAlgHomEquiv K)), Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_arrangement_complement, Nat.card_eq_fintype_card]

/-- **`#X'(k_n) = (qⁿ-2)(qⁿ-3)`** for the arrangement scheme over a finite field `k` with `q`
elements (S-E0, counting part). -/
theorem pointCountOfDegree_arrangement [Fintype k] (n : ℕ) [NeZero n] :
    (pointCountOfDegree (arrangementStructure k) n : ℤ) =
      ((Fintype.card k : ℤ) ^ n - 2) * ((Fintype.card k : ℤ) ^ n - 3) := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  unfold pointCountOfDegree pointCount
  rw [natCard_fieldValuedPoints_arrangement]
  have h : Nat.card (ULift.{u} (FiniteField.Extension k (ringChar k) n)) = Fintype.card k ^ n := by
    rw [Nat.card_congr Equiv.ulift, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  rw [h]
  push_cast
  rfl

end Arrangement

section ChiArrangement

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ)

variable [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
  ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
    (SmallEtale.topology B S.1 S.property)
    (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
variable [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
  HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [∀ n : ℕ, HasWeakSheafify
  (SmallEtale.topology B X.1 X.property)
  (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [AlgebraicGeometry.IsNoetherian X.1] [QuasiSeparatedSpace X.1] [Fact ℓ.Prime]

variable {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

include hcard in
/-- **`χ(X') = 2`** (S-E0): the ℓ-adic Euler characteristic `∑ᵢ (-1)ⁱ dim Hⁱ_c(X'_k̄, ℚ_ℓ)` of
the arrangement scheme `X' = {r(r-1)w(w-1)(rw-1) ≠ 0}` over a finite field `k` of characteristic
`p ≠ ℓ` is `2`.  (`X` is `X'` as an object of the big étale site `B`, `f` its structure morphism.)
-/
theorem chi_arrangement_eq_two (hℓp : ℓ ≠ p) (hX : X.1 = arrangementScheme k)
    (hf : f = eqToHom hX ≫ arrangementStructure k) :
    chiConst B X ℓ f j kbar = 2 := by
  refine chiConst_eq_two_of_pointCount B X ℓ f j kbar p q hcard hℓp (fun n _ => ?_)
  obtain ⟨X1, hX1⟩ := X
  dsimp only at hX
  subst hX
  subst hf
  simpa using pointCountOfDegree_arrangement (k := k) n

end ChiArrangement

end DirichletWeylBound.CharSum
