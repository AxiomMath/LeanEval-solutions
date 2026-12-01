module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.CrossTermData
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.Conjugates
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.CrossTermRoots
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveLinearTraceFormula
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveLinearCoinvariants
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsRepresentation

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# NS-c c1: the rank-one `E`-sheaf `𝓛_θ` on `U` and its cohomology

* `rankOneRep θ`: the representation `G → GL₁(E)` attached to a character `θ : G →* Eˣ`;
  `continuous_restrictScalarsRep_rankOneRep`: `Res_b` of it is continuous when `θ` is.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.NoStableLine

section Rep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
  [FiniteDimensional ℚ_[ℓ] E]

/-- The `1 × 1` representation attached to a character. -/
def rankOneRep (θ : G →* Eˣ) : G →* GL (Fin 1) E :=
  (Units.map (Matrix.scalar (Fin 1) : E →+* Matrix (Fin 1) (Fin 1) E).toMonoidHom).comp θ

@[simp] lemma rankOneRep_val (θ : G →* Eˣ) (g : G) :
    ((rankOneRep θ g : GL (Fin 1) E) : Matrix (Fin 1) (Fin 1) E) = Matrix.scalar (Fin 1) (θ g :
        E) :=
  rfl

lemma continuous_restrictScalarsRep_rankOneRep {d : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E)
    (θ : G →* Eˣ) (hθ : Continuous θ) : Continuous (restrictScalarsRep b (rankOneRep θ)) := by
  refine continuous_restrictScalarsRep b _ ?_
  refine continuous_pi fun p => continuous_pi fun q => ?_
  obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, l'⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [rankOneRep_val, restrictScalarsMatrix_apply]
  let L : E →ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
    (Matrix.entryLinearMap ℚ_[ℓ] ℚ_[ℓ] l l').comp (Algebra.leftMulMatrix b).toLinearMap
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have hθ' : Continuous fun g => ((θ g : Eˣ) : E) := Units.continuous_val.comp hθ
  have e : ∀ g, Algebra.leftMulMatrix b ((Matrix.scalar (Fin 1) (θ g : E)) i j) l l' =
      L ((Matrix.scalar (Fin 1) (θ g : E)) i j) := fun g => rfl
  simp_rw [e]
  refine hL.comp ?_
  by_cases hij : i = j
  · subst hij
    simpa using hθ'
  · simpa [hij] using continuous_const

end Rep

section Coinv

variable {G : Type*} [Group G] {E : Type} [NormedField E] (θ : G →* Eˣ) (N : Subgroup G)

lemma matrixRepresentation_rankOneRep_apply (g : G) (v : Fin 1 → E) :
    matrixRepresentation (rankOneRep θ) g v = (θ g : E) • v := by
  ext i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simp only [Fin.isValue, matrixRepresentation_apply, Matrix.mulVec, dotProduct,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul,
    mul_eq_mul_right_iff]
  left
  show (Matrix.scalar (Fin 1) (θ g : E)) 0 0 = _
  simp

/-- The restriction to `N` of the rank-one representation attached to `θ`. -/
abbrev rkRho : Representation E N (Fin 1 → E) :=
  (matrixRepresentation (rankOneRep θ)).comp N.subtype

lemma finrank_coinvariants_rankOne_le :
    Module.finrank E (Representation.Coinvariants (rkRho θ N)) ≤ 1 := by
  have := LinearMap.finrank_range_le (Representation.Coinvariants.mk (rkRho θ N))
  rwa [LinearMap.range_eq_top.2 (Representation.Coinvariants.mk_surjective _), finrank_top,
    Module.finrank_fin_fun] at this

lemma theta_eq_one_of_nontrivial_coinvariants [Nontrivial (Representation.Coinvariants (rkRho θ
    N))] :
    ∀ n ∈ N, (θ n : E) = 1 := by
  intro n hn
  by_contra hne
  have hsub : Subsingleton (Representation.Coinvariants (rkRho θ N)) := by
    refine ⟨fun a b => ?_⟩
    have key : ∀ v : Fin 1 → E, Representation.Coinvariants.mk (rkRho θ N) v = 0 := by
      intro v
      have h1 := Representation.Coinvariants.mk_self_apply (rkRho θ N) ⟨n, hn⟩ v
      have h2 : rkRho θ N ⟨n, hn⟩ v = (θ n : E) • v := matrixRepresentation_rankOneRep_apply θ n v
      rw [h2, map_smul] at h1
      have h3 : ((θ n : E) - 1) • Representation.Coinvariants.mk (rkRho θ N) v = 0 := by
        rw [sub_smul, h1, one_smul, sub_self]
      exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)
    induction a using Representation.Coinvariants.induction_on with | _ a
    induction b using Representation.Coinvariants.induction_on with | _ b
    rw [key a, key b]
  exact not_subsingleton _ hsub

variable [N.Normal]

lemma coinvariantsFrobenius_rankOne (φ : G) :
    coinvariantsFrobenius N (rankOneRep θ) φ = (θ φ : E) • (1 : Module.End E _) := by
  refine LinearMap.ext fun w => ?_
  induction w using Representation.Coinvariants.induction_on with | _ v
  simp [coinvariantsFrobenius, Representation.Coinvariants.lift_mk,
    matrixRepresentation_rankOneRep_apply]

end Coinv

section Root

/-- A scalar endomorphism of a line has the scalar as its only characteristic root. -/
lemma root_of_scalar {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ι : K →+* ℂ) (c : K) (F : Module.End K V)
    (hF : F = c • (1 : Module.End K V)) (z : ℂ)
    (hz : (F.charpoly.map ι).IsRoot z) : 0 < Module.finrank K V ∧ z = ι c := by
  rw [hF, charpoly_scalar] at hz
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, pow_eq_zero_iff', sub_eq_zero] at hz
  refine ⟨Nat.pos_of_ne_zero fun h0 => hz.2 h0, hz.1⟩

end Root

section Shrink

/-- A finite-dimensional `E`-vector space in a higher universe is isomorphic to `Fin n → E`; the
trace of powers and the characteristic polynomial of an endomorphism are unchanged. -/
theorem exists_typeZero_model {E : Type} [Field E] {V : Type 1} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (φ : Module.End E V) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module E W) (_ : FiniteDimensional E W)
      (ψ : Module.End E W),
      (∀ k : ℕ, LinearMap.trace E W (ψ ^ k) = LinearMap.trace E V (φ ^ k)) ∧
      ψ.charpoly = φ.charpoly ∧ Module.finrank E W = Module.finrank E V := by
  let e : V ≃ₗ[E] (Fin (Module.finrank E V) → E) := (Module.finBasis E V).equivFun
  refine ⟨Fin (Module.finrank E V) → E, inferInstance, inferInstance, inferInstance, e.conj φ,
    fun k => ?_, LinearEquiv.charpoly_conj e φ, by simp⟩
  have : (e.conj φ) ^ k = e.conj (φ ^ k) := by
    induction k with
    | zero =>
      ext v
      simp [LinearEquiv.conj_apply]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        e.conj_comp]
  rw [this, LinearMap.trace_conj']

end Shrink

section Geometry

/-- The big étale site containing `U`. -/
abbrev ctSite (U : Scheme.{0}) : BigEtaleSite.{0} := BigEtaleSite.containing U

/-- `U` as an object of `ctSite U`. -/
abbrev ctObj (U : Scheme.{0}) : (ctSite U).Scheme := ⟨U, BigEtaleSite.contains_containing U⟩

/-- A compactification of `U → Spec k` (Nagata). -/
def ctComp {k : Type} [Field k] {U : Scheme.{0}} (f : U ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] [IsSeparated f] : CompactificationOf (Over.mk f) :=
  Classical.choice IsCofiltered.nonempty

variable {k : Type} [Field k] [Fintype k] {U : Scheme.{0}} [ConnectedSpace U]
  (f : U ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  [SmoothOfRelativeDimension 1 f] [IsNoetherian U]
  [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
    (algebraMap k (AlgebraicClosure k)))))]
  (x : GeometricPoint U) (ℓ : ℕ) [Fact ℓ.Prime] (p n : ℕ) [Fact p.Prime] [CharP k p]
  (hcard : Fintype.card k = p ^ n) (hℓp : ℓ ≠ p)
  (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] (ι' : E →+* ℂ)
  (θ : EtaleFundamentalGroup U x →* Eˣ) (hθ : Continuous θ)

/-- The rank-one `E`-sheaf `𝓛_θ` on `U` (restriction of scalars along a `ℚ_ℓ`-basis of `E`). -/
abbrev ctSheaf :=
  restrictScalarsRepCoefficientSheaf (ctSite U) (ctObj U) x (Module.finBasis ℚ_[ℓ] E)
    (rankOneRep θ) (continuous_restrictScalarsRep_rankOneRep _ θ hθ)

/-- `H^i_c(U_{k̄}, 𝓛_θ ⊗ ℚ_ℓ)`. -/
abbrev ctCoh (i : ℤ) : Type 1 :=
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology (ctSite U) (ctObj U) ℓ f (ctComp f)
    (AlgebraicClosure k) (ctSheaf x ℓ E θ hθ).toLAdicSheaf i

/-- The `E`-module structure on `H^i_c`. -/
instance ctModule (i : ℤ) : Module E (ctCoh f x ℓ E θ hθ i) :=
  (ctSheaf x ℓ E θ hθ).rationalCohomologyModule f (ctComp f) (AlgebraicClosure k) i E

instance ctScalarTower (i : ℤ) : IsScalarTower ℚ_[ℓ] E (ctCoh f x ℓ E θ hθ i) :=
  (ctSheaf x ℓ E θ hθ).rationalCohomologyModule_isScalarTower f (ctComp f) (AlgebraicClosure k) i E
    (algebraMap_conjIntegralSubring_algebraMap _ _)

include hcard hℓp in
/-- `H^i_c` is a finite-dimensional `E`-vector space. -/
theorem ctFiniteDimensional (i : ℤ) : FiniteDimensional E (ctCoh f x ℓ E θ hθ i) := by
  have : IsAlgClosed (AlgebraicClosure k) := AlgebraicClosure.isAlgClosed k
  have : Nonempty U := ConnectedSpace.toNonempty
  have hdim : topologicalKrullDim U ≤ 1 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 f).le
  have : Module.Finite ℚ_[ℓ] (ctCoh f x ℓ E θ hθ i) :=
    LAdicSheaf.finite_rationalGeometricCompactlySupportedCohomology_of_topologicalKrullDim_le_one
      (ctSite U) (ctObj U) ℓ f (ctComp f) (AlgebraicClosure k) p n hcard hdim _ i
  exact Module.Finite.of_restrictScalars_finite ℚ_[ℓ] E _

/-- The `E`-linear geometric Frobenius on `H^i_c`. -/
abbrev ctFrob (i : ℤ) : Module.End E (ctCoh f x ℓ E θ hθ i) :=
  (ctSheaf x ℓ E θ hθ).rationalGeometricCompactlySupportedFrobenius f (ctComp f)
    (AlgebraicClosure k) i E p n hcard

include hcard hℓp hθ in
/-- **`H^2_c` of `𝓛_θ`** is the geometric coinvariants: of dimension `≤ 1`, and if nonzero the
Frobenius eigenvalue has absolute value `#k` (as `θ` is trivial on the geometric `π₁` and `θ(φ)^d =
θ(F_y)` has absolute value one for a closed point `y` of degree `d`). -/
theorem ct_H2
    (hunit : ∀ (y : closedPoints U) (k : ℕ), 0 < k →
      ‖ι' ((θ (geometricFrobeniusFamily f x y ^ k) : Eˣ) : E)‖ = 1) :
    haveI := ctFiniteDimensional f x ℓ p n hcard hℓp E θ hθ
    Module.finrank E (ctCoh f x ℓ E θ hθ 2) ≤ 1 ∧
    (∀ z : ℂ, ((ctFrob f x ℓ p n hcard E θ hθ 2).charpoly.map ι').IsRoot z →
      ‖z‖ = ((p ^ n : ℕ) : ℝ)) := by
  haveI := ctFiniteDimensional f x ℓ p n hcard hℓp E θ hθ
  have : IsAlgClosed (AlgebraicClosure k) := AlgebraicClosure.isAlgClosed k
  obtain ⟨φ, hφ⟩ := exists_etaleFundamentalGroupMap_eq_finiteFieldFrobenius_inv p n hcard f x
    (AlgebraicClosure k)
  set N := (etaleFundamentalGroupMap f x).toMonoidHom.ker with hN
  obtain ⟨e, he⟩ : ∃ e : ctCoh f x ℓ E θ hθ 2 ≃ₗ[E] Representation.Coinvariants (rkRho θ N),
      ∀ v, e (ctFrob f x ℓ p n hcard E θ hθ 2 v) =
        ((p ^ n : ℕ) : E) • coinvariantsFrobenius N (rankOneRep θ) φ (e v) :=
    curveLinearCoinvariantsInput (ctSite U) (ctObj U) ℓ k f (ctComp f)
      (AlgebraicClosure k) p n hcard hℓp x E (Module.finBasis ℚ_[ℓ] E) (rankOneRep θ)
      (continuous_restrictScalarsRep_rankOneRep _ θ hθ) φ hφ
  have hfr : Module.finrank E (ctCoh f x ℓ E θ hθ 2) ≤ 1 := by
    rw [e.finrank_eq]; exact finrank_coinvariants_rankOne_le θ N
  refine ⟨hfr, fun z hz => ?_⟩
  -- the Frobenius is the scalar `q * θ φ`
  set q : E := ((p ^ n : ℕ) : E) with hq
  have hF : ctFrob f x ℓ p n hcard E θ hθ 2 = (q * (θ φ : E)) • (1 : Module.End E _) := by
    refine LinearMap.ext fun v => e.injective ?_
    have := he v
    rw [coinvariantsFrobenius_rankOne] at this
    simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul,
        mul_smul] at this ⊢
    rw [this]
  obtain ⟨hpos, hzc⟩ := root_of_scalar ι' (q * (θ φ : E)) _ hF z hz
  have hnt : Nontrivial (Representation.Coinvariants (rkRho θ N)) := by
    have : 0 < Module.finrank E (Representation.Coinvariants (rkRho θ N)) := by
      rw [← e.finrank_eq]; exact hpos
    exact Module.nontrivial_of_finrank_pos this
  have hN1 := theta_eq_one_of_nontrivial_coinvariants θ N
  -- a closed point
  have hne : Nonempty U := ConnectedSpace.toNonempty
  obtain ⟨y0, -, hy0⟩ := (isClosed_univ (X := U)).exists_closed_singleton Set.univ_nonempty
  set y : closedPoints U := ⟨y0, hy0⟩
  haveI := finite_residueField f y.1 y.2
  have hmem := inv_pow_mul_geometricFrobeniusFamily_mem_ker p n hcard f x y φ hφ
  have h1 := hN1 _ hmem
  rw [map_mul, map_inv, map_pow, Units.val_mul, Units.val_inv_eq_inv_val] at h1
  have h2 : (θ (geometricFrobeniusFamily f x y) : E) = (θ φ : E) ^ residueDegree f y.1 := by
    have hne : ((θ φ : Eˣ) : E) ^ residueDegree f y.1 ≠ 0 := pow_ne_zero _ (θ φ).ne_zero
    rw [Units.val_pow_eq_pow_val] at h1
    field_simp at h1
    linear_combination h1
  have h3 := hunit y 1 one_pos
  rw [pow_one, h2, map_pow, norm_pow] at h3
  have h4 : ‖ι' (θ φ : E)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (residueDegree_pos f y.1 y.2).ne').1 h3
  rw [hzc, map_mul, norm_mul, h4, mul_one, hq, map_natCast]
  simp

include hcard hℓp hθ in
/-- The trace formula for `𝓛_θ` on `U`, `ι'`-transported: the point sum
`Σ_{deg y ∣ N} deg y · ι' θ(F_y^{N/deg y})` is the alternating sum of the traces of `π^{*N}` on
`H^i_c`. -/
theorem ct_traceFormula {N : ℕ} (hN : 0 < N) :
    haveI := ctFiniteDimensional f x ℓ p n hcard hℓp E θ hθ
    frobSumK f x (fun g => ι' ((θ g : Eˣ) : E)) N =
      ι' (LinearMap.trace E (ctCoh f x ℓ E θ hθ 0) (ctFrob f x ℓ p n hcard E θ hθ 0 ^ N)) -
      ι' (LinearMap.trace E (ctCoh f x ℓ E θ hθ 1) (ctFrob f x ℓ p n hcard E θ hθ 1 ^ N)) +
      ι' (LinearMap.trace E (ctCoh f x ℓ E θ hθ 2) (ctFrob f x ℓ p n hcard E θ hθ 2 ^ N)) := by
  haveI := ctFiniteDimensional f x ℓ p n hcard hℓp E θ hθ
  have htf := curveLinearTraceFormulaInput (ctSite U) (ctObj U) ℓ k f (ctComp f) (AlgebraicClosure
      k)
    p n hcard hℓp x E (Module.finBasis ℚ_[ℓ] E) (rankOneRep θ)
    (continuous_restrictScalarsRep_rankOneRep _ θ hθ) N hN
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at htf
  have h1 : ∀ y : closedPoints U,
      (((rankOneRep θ (geometricFrobeniusFamily f x y)).val) ^ (N / residueDegree f y.1)).trace =
        ((θ (geometricFrobeniusFamily f x y ^ (N / residueDegree f y.1)) : Eˣ) : E) := by
    intro y
    rw [rankOneRep_val, ← map_pow, Matrix.scalar_apply, Matrix.trace_diagonal]
    simp [map_pow]
  simp_rw [h1] at htf
  have h2 := congrArg ι' htf
  rw [map_add, map_add] at h2
  unfold frobSumK
  have h3 := map_finsum_residueDegree_dvd f ι'.toAddMonoidHom
    (fun y : closedPoints U => (residueDegree f y.1 : E) *
      ((θ (geometricFrobeniusFamily f x y ^ (N / residueDegree f y.1)) : Eˣ) : E)) N hN
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_mul, map_natCast] at h3
  rw [← h3, h2]
  simp
  ring

include hcard hℓp hθ in
/-- **Weil II for `𝓛_θ`, any degree**: if `θ(F_y^k)` has absolute value one along every embedding
`ι'' : E → ℂ` extending `ι'|ℚ_ℓ`, every root along `ι'` of the characteristic polynomial of the
`E`-linear Frobenius on `H^i_c(U_k̄, 𝓛_θ)` has absolute value `(p^n)^(w/2)` for an integer
`w ≤ i`.  (Stacks' unconditional weight bound for `Res_b 𝓛_θ` along `ι'|ℚ_ℓ`, which is pointwise
`ι`-pure of weight `0` and `ι`-realizable, then
`isCharpolyNormMixedOfWeightLE_restrictScalars_iff`.) -/
theorem ct_weights
    (hunit : ∀ (y : closedPoints U) (k : ℕ), 0 < k →
      IsUnitAtConj ℓ ι' ((θ (geometricFrobeniusFamily f x y ^ k) : Eˣ) : E)) (i : ℤ) :
    haveI := ctFiniteDimensional f x ℓ p n hcard hℓp E θ hθ
    ∀ z : ℂ, ((ctFrob f x ℓ p n hcard E θ hθ i).charpoly.map ι').IsRoot z →
      ∃ w : ℤ, w ≤ i ∧ ‖z‖ = ((p ^ n : ℕ) : ℝ) ^ ((w : ℝ) / 2) := by
  haveI := ctFiniteDimensional f x ℓ p n hcard hℓp E θ hθ
  have : IsAlgClosed (AlgebraicClosure k) := AlgebraicClosure.isAlgClosed k
  set b := Module.finBasis ℚ_[ℓ] E with hb
  set ρ := restrictScalarsRep b (rankOneRep θ) with hρdef
  have hρ : Continuous ρ := continuous_restrictScalarsRep_rankOneRep b θ hθ
  set ι : ℚ_[ℓ] →+* ℂ := ι'.comp (algebraMap ℚ_[ℓ] E) with hι
  have hnorm : ∀ (y : closedPoints U) (z : ℂ),
      (((ρ (geometricFrobeniusFamily f x y) : GL (Fin (1 * Module.finrank ℚ_[ℓ] E)) ℚ_[ℓ]) :
        Matrix (Fin (1 * Module.finrank ℚ_[ℓ] E)) (Fin (1 * Module.finrank ℚ_[ℓ]
            E)) ℚ_[ℓ]).charpoly.map
          ι).IsRoot z → ‖z‖ = 1 := by
    intro y z hz
    rw [hρdef, restrictScalarsRep_val, rankOneRep_val] at hz
    obtain ⟨ι'', hι'', rfl⟩ := isRoot_charpoly_restrictScalarsMatrix_scalar b _ ι z hz
    have := hunit y 1 one_pos
    rw [pow_one] at this
    exact this ι'' fun q => by rw [hι'']; rfl
  have hmix : LAdicSheaf.IsPointwiseMixedOfWeightLE (ctSite U) (ctObj U) ℓ f
      (LAdicSheaf.representationSheaf (ctSite U) (ctObj U) x ρ hρ) (p ^ n) ι 0 := by
    rw [LAdicSheaf.isPointwiseMixedOfWeightLE_representationSheaf_iff]
    intro y z hz
    exact ⟨0, le_rfl, by rw [hnorm y z hz]; simp⟩
  have hreal := LAdicSheaf.isIotaRealizable_representationSheaf (ctSite U) (ctObj U) ℓ f x ρ hρ
    (isIotaRealizable_of_norm_eq_one f x hρ hnorm)
  have hS := satisfiesWeightBound_unconditional (ctSite U) ℓ (AlgebraicClosure k) p n hcard hℓp ι
    (ctObj U) f
  intro z hz
  haveI : FiniteDimensional ℚ_[ℓ] (ctCoh f x ℓ E θ hθ i) := Module.Finite.trans E _
  have hl := LAdicSheaf.representationSheaf_isLisse (ctSite U) (ctObj U) x ρ hρ
  have hfd : FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      (ctSite U) (ctObj U) ℓ f (ctComp f) (AlgebraicClosure k)
      (LAdicSheaf.representationSheaf (ctSite U) (ctObj U) x ρ hρ) i) := this
  have h := @hS (ctComp f) (LAdicSheaf.representationSheaf (ctSite U) (ctObj U) x ρ hρ) 0
    hl hmix hreal i hfd
  rw [zero_add] at h
  exact (isCharpolyNormMixedOfWeightLE_restrictScalars_iff (ctFrob f x ℓ p n hcard E θ hθ i)
    (p ^ n) ι i).1 h ι' (fun c => rfl) z hz

include hcard hℓp hθ in
/-- **(`H^0_c`, `H^1_c`)**  The weights of the compactly supported
cohomology of the rank-one `E`-sheaf `𝓛_θ` on `U` (with `|ι' θ(F_y^k)| = 1`): `H^0_c` has weights
`≤ 0` and `H^1_c` weights `≤ 1` (Weil II; the hypothesis `hunit` is unit weight along ALL
embeddings extending `ι'|ℚ_ℓ`, which is what
Stacks' `weightBound` / `WeilIICurveBound` for `Res_b 𝓛_θ` need). -/
theorem crossTerm_weights_H01_one_field
    (hunit : ∀ (y : closedPoints U) (k : ℕ), 0 < k →
      IsUnitAtConj ℓ ι' ((θ (geometricFrobeniusFamily f x y ^ k) : Eˣ) : E)) :
    haveI := ctFiniteDimensional f x ℓ p n hcard hℓp E θ hθ
    (∀ z : ℂ, ((ctFrob f x ℓ p n hcard E θ hθ 0).charpoly.map ι').IsRoot z → ‖z‖ ≤ 1) ∧
    (∀ z : ℂ, ((ctFrob f x ℓ p n hcard E θ hθ 1).charpoly.map ι').IsRoot z →
      ‖z‖ ≤ Real.sqrt ((p ^ n : ℕ) : ℝ)) := by
  have hq : (1 : ℝ) ≤ ((p ^ n : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨w, hw, h⟩ := ct_weights f x ℓ p n hcard hℓp E ι' θ hθ hunit 0 z hz
    rw [h]
    refine Real.rpow_le_one_of_one_le_of_nonpos hq ?_
    have : (w : ℝ) ≤ 0 := by exact_mod_cast hw
    linarith
  · obtain ⟨w, hw, h⟩ := ct_weights f x ℓ p n hcard hℓp E ι' θ hθ hunit 1 z hz
    rw [h, Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le hq ?_
    have : (w : ℝ) ≤ 1 := by exact_mod_cast hw
    linarith

include hcard hℓp hθ in
/-- **The `CrossTermData` of the rank-one `E`-sheaf `𝓛_θ`** (`m = 1`, over `k` with `#k = p ^ n`):
the cohomology groups `H^i_c`, `i = 0, 1, 2`, transported to `Type`, with the trace formula
(`ct_traceFormula`) and the weights (`crossTerm_weights_one_field`). -/
theorem crossTermData_one_field_aux
    (hunit : ∀ (y : closedPoints U) (k : ℕ), 0 < k →
      IsUnitAtConj ℓ ι' ((θ (geometricFrobeniusFamily f x y ^ k) : Eˣ) : E)) :
    Nonempty (CrossTermData 1 (p ^ n) E ι' (frobSumK f x (fun g => ι' ((θ g : Eˣ) : E)))) := by
  haveI := ctFiniteDimensional f x ℓ p n hcard hℓp E θ hθ
  obtain ⟨hw0, hw1⟩ := crossTerm_weights_H01_one_field f x ℓ p n hcard hℓp E ι' θ hθ hunit
  obtain ⟨hw2, hw3⟩ := ct_H2 f x ℓ p n hcard hℓp E ι' θ hθ fun y k hk => (hunit y k hk).norm_eq
  obtain ⟨W0, a0, m0, f0, ψ0, t0, c0, r0⟩ := exists_typeZero_model (ctFrob f x ℓ p n hcard E θ hθ 0)
  obtain ⟨W1, a1, m1, f1, ψ1, t1, c1, r1⟩ := exists_typeZero_model (ctFrob f x ℓ p n hcard E θ hθ 1)
  obtain ⟨W2, a2, m2, f2, ψ2, t2, c2, r2⟩ := exists_typeZero_model (ctFrob f x ℓ p n hcard E θ hθ 2)
  refine ⟨@CrossTermData.mk 1 (p ^ n) E _ ι' _ W0 W1 W2 a0 a1 a2 m0 m1 m2 f0 f1 f2 ψ0 ψ1 ψ2
    (fun K hK => ?_) ?_ ?_ ?_ ?_⟩
  · rw [t0, t1, t2, one_mul]
    exact ct_traceFormula f x ℓ p n hcard hℓp E ι' θ hθ (by omega)
  · intro z hz
    rw [c0] at hz
    exact hw0 z hz
  · intro z hz
    rw [c1] at hz
    simpa using hw1 z hz
  · rw [r2]; exact hw2
  · intro z hz
    rw [c2] at hz
    simpa using hw3 z hz

end Geometry

end DirichletWeylBound.CharSum.NoStableLine
