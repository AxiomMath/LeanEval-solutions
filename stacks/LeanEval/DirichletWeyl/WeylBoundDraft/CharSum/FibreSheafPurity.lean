module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Assembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreDet
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibreH1c
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusPoincarePairing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RankinTraceFormula

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Purity of the fibre cohomology (leaf `L1.B2`, BLUEPRINT-CS-L1.md §2 B)

Deligne's argument (no Jacobi sums).  Let `V_c = H¹_c(C°_k̄, 𝓛_r)` and `V = H¹(C°_k̄, 𝓛_r)`.

* **B2a** (weights `≥ 1` of ordinary cohomology): every Frobenius eigenvalue on `V` has `|z| ≥
q^{1/2}` (Poincaré duality `H¹(C°, 𝓛) ≅ H¹_c(C°, 𝓛^∨)^∨(−1)` and `weightBound` for `𝓛^∨`).
* **B2b** (forget supports): `H¹_c → H¹` is injective, since its kernel is a quotient of
  `⊕_x (j_*𝓛)_x̄ = ⊕_x 𝓛^{I_x}` which vanishes for nontrivial local characters
  (SGA 4½ [Sommes trig.] §1; Katz GKM 4.1).
* **B2c** (this file, proved): combining, `|z| = q^{1/2}` for every eigenvalue on `V_c`;
  and for a `2 × 2` matrix with the same `Tr` and `Tr(·²)` as `F_c` the same holds (`αβ` identity).

The cohomological leaves are packaged in `FibreH1Data`; instantiating it needs the fibre
identification ``.
-/

@[expose] public section

open Polynomial Module AlgebraicGeometry

namespace DirichletWeylBound.CharSum

section Abstract

variable {K : Type*} [Field K] (ι : K →+* ℂ)

/-- **B2c, linear algebra.**  If `j : V_c → V` is an injective Frobenius-equivariant map between
spaces of the same finite dimension (`dim H¹_c = dim H¹ = 2`), every complex eigenvalue of `F` on
`V` has
`‖z‖ ≥ s`, and every one of `F_c` on `V_c` has `‖z‖ ≤ s`, then every complex eigenvalue of `F_c` has
`‖z‖ = s`. -/
theorem norm_eq_of_injective_equivariant {Vc V : Type*} [AddCommGroup Vc] [Module K Vc]
    [AddCommGroup V] [Module K V] [FiniteDimensional K Vc] [FiniteDimensional K V]
    (hdim : finrank K Vc = finrank K V)
    (Fc : End K Vc) (F : End K V) (j : Vc →ₗ[K] V) (hj : Function.Injective j)
    (hjF : ∀ v, j (Fc v) = F (j v)) (s : ℝ)
    (hge : ∀ z : ℂ, (F.charpoly.map ι).IsRoot z → s ≤ ‖z‖)
    (hle : ∀ z : ℂ, (Fc.charpoly.map ι).IsRoot z → ‖z‖ ≤ s) :
    ∀ z : ℂ, (Fc.charpoly.map ι).IsRoot z → ‖z‖ = s := by
  intro z hz
  refine le_antisymm (hle z hz) (hge z ?_)
  have hsurj : Function.Surjective j := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hdim).1 hj
  let e : Vc ≃ₗ[K] V := LinearEquiv.ofBijective j ⟨hj, hsurj⟩
  have h1 : e.conj Fc = F := by
    ext v
    obtain ⟨u, rfl⟩ := hsurj v
    have : e.symm (j u) = u := e.symm_apply_eq.2 rfl
    simp [LinearEquiv.conj_apply, this]
    exact hjF u
  rwa [← h1, LinearEquiv.charpoly_conj]

/-- Two `2 × 2` matrices over a field of characteristic `0` with the same `Tr` and `Tr (·²)` have
the same
characteristic polynomial (`det = (Tr² − Tr(·²)) / 2`; this is leaf `L1.B1`). -/
theorem charpoly_eq_of_trace_eq [CharZero K] (A B : Matrix (Fin 2) (Fin 2) K)
    (h1 : A.trace = B.trace) (h2 : (A * A).trace = (B * B).trace) : A.charpoly = B.charpoly := by
  have hd : A.det = B.det := by
    have h2' : (2 : K) * A.det = 2 * B.det := by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
      simp only [Matrix.det_fin_two]
      linear_combination (A 0 0 + A 1 1) * h1 + (B 0 0 + B 1 1) * h1 - h2 - 0 * h1
    exact mul_left_cancel₀ two_ne_zero h2'
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, h1, hd]

/-- **Leaf `L1.B1`.**  If the power sums `s₁ = α + β`, `s₂ = α² + β²` are given, then
`α β = (s₁² - s₂) / 2`. -/
theorem mul_eq_of_pow_sums [CharZero K] (α β s₁ s₂ : K) (h1 : s₁ = α + β) (h2 : s₂ = α ^ 2 + β ^ 2)
    :
    α * β = (s₁ ^ 2 - s₂) / 2 := by
  subst h1 h2
  field_simp
  ring

/-- Sign convention `α^k + β^k = -I_k` (`I_k = I_{q^k}(r)`): `αβ = (I₁² + I₂) / 2`. -/
theorem mul_eq_of_neg_pow_sums [CharZero K] (α β I₁ I₂ : K) (h1 : -I₁ = α + β)
    (h2 : -I₂ = α ^ 2 + β ^ 2) : α * β = (I₁ ^ 2 + I₂) / 2 := by
  have := mul_eq_of_pow_sums α β (-I₁) (-I₂) h1 h2
  rw [this]; ring

/-- **B2c, assembled.**  Let `V_c` (`dim = 2`) carry the Frobenius `F_c` with `Tr F_c = Tr A`,
`Tr F_c² = Tr A²` for a `2 × 2` matrix `A` (the Frobenius of `ρ`), and let `F_c` satisfy
`‖z‖ = s` for all complex eigenvalues.  Then so does `A`. -/
theorem norm_eq_of_trace_eq [CharZero K] {Vc : Type*} [AddCommGroup Vc] [Module K Vc]
    [FiniteDimensional K Vc]
    (hVc : finrank K Vc = 2) (Fc : End K Vc) (A : Matrix (Fin 2) (Fin 2) K)
    (h1 : LinearMap.trace K Vc Fc = A.trace)
    (h2 : LinearMap.trace K Vc (Fc * Fc) = (A * A).trace) (s : ℝ)
    (hFc : ∀ z : ℂ, (Fc.charpoly.map ι).IsRoot z → ‖z‖ = s) :
    ∀ z : ℂ, (A.charpoly.map ι).IsRoot z → ‖z‖ = s := by
  let b : Basis (Fin 2) K Vc := finBasisOfFinrankEq K Vc hVc
  have hA : A.charpoly = Fc.charpoly := by
    rw [← LinearMap.charpoly_toMatrix Fc b]
    refine (charpoly_eq_of_trace_eq _ _ ?_ ?_).symm
    · rw [← LinearMap.trace_eq_matrix_trace K b, h1]
    · rw [← LinearMap.toMatrix_mul, ← LinearMap.trace_eq_matrix_trace K b, h2]
  rw [hA]; exact hFc

/-- **The cohomological input of `L1.B2`** for one rational point `r` of `U_g` (`q = p^N`): the
spaces
`H¹_c(C°_k̄, 𝓛_r)` and `H¹(C°_k̄, 𝓛_r)` of dimension `2` with their Frobenii, the forget-supports
map `j`, and
* **B2a** `weights_ge`: all eigenvalues on `H¹` have `‖z‖ ≥ q^{1/2}` (Poincaré duality +
`weightBound` for `𝓛^∨`),
* **B2b** `inj`: `j` is injective (the inertia invariants of `𝓛` at `0, 1, 1/r, ∞` vanish),
* **T4** `weights_le`: all eigenvalues on `H¹_c` have `‖z‖ ≤ q^{1/2}` (`weightBound`). -/
structure FibreH1Data (K : Type*) [Field K] (ι : K →+* ℂ) (s : ℝ) where
  Vc : Type
  V : Type
  [acVc : AddCommGroup Vc]
  [mVc : Module K Vc]
  [acV : AddCommGroup V]
  [mV : Module K V]
  [fdVc : FiniteDimensional K Vc]
  [fdV : FiniteDimensional K V]
  finrank_Vc : finrank K Vc = 2
  finrank_V : finrank K V = 2
  Fc : End K Vc
  F : End K V
  j : Vc →ₗ[K] V
  equivariant : ∀ v, j (Fc v) = F (j v)
  inj : Function.Injective j
  weights_ge : ∀ z : ℂ, (F.charpoly.map ι).IsRoot z → s ≤ ‖z‖
  weights_le : ∀ z : ℂ, (Fc.charpoly.map ι).IsRoot z → ‖z‖ ≤ s

attribute [instance] FibreH1Data.acVc FibreH1Data.mVc FibreH1Data.acV FibreH1Data.mV
  FibreH1Data.fdVc FibreH1Data.fdV

/-- **Purity from the cohomological data** (Deligne's argument). -/
theorem FibreH1Data.norm_eq {K : Type*} [Field K] {ι : K →+* ℂ} {s : ℝ} (D : FibreH1Data K ι s) :
    ∀ z : ℂ, (D.Fc.charpoly.map ι).IsRoot z → ‖z‖ = s :=
  norm_eq_of_injective_equivariant ι (D.finrank_Vc.trans D.finrank_V.symm) D.Fc D.F D.j D.inj
    D.equivariant s D.weights_ge D.weights_le

/-- **B2a, linear algebra (Poincaré duality step).**  Let `B : V × W → K` be a perfect pairing of
finite-dimensional spaces (`V = H¹(C°_k̄, 𝓛)`, `W = H¹_c(C°_k̄, 𝓛^∨)`) which is
Frobenius-equivariant up to the Tate twist, `B (F v) (G w) = q B v w`.  If every complex eigenvalue
of `G` has `‖w‖ ≤ q^{1/2}` (`weightBound` for `𝓛^∨`), then every complex eigenvalue `z` of `F` has
`‖z‖ ≥ q^{1/2}`
(eigenvalues pair as `z ↦ q / z`, `‖z‖ = q / ‖w‖`). -/
theorem weights_ge_of_isPerfPair {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] {B : V →ₗ[K] W →ₗ[K] K}
    [B.IsPerfPair] (F : End K V) (G : End K W) (q : ℕ) (hq : 1 < q)
    (hFG : ∀ v w, B (F v) (G w) = (q : K) * B v w)
    (hG : ∀ w : ℂ, (G.charpoly.map ι).IsRoot w → ‖w‖ ≤ Real.sqrt q) :
    ∀ z : ℂ, (F.charpoly.map ι).IsRoot z → Real.sqrt q ≤ ‖z‖ := by
  intro z hz
  have hqK : (q : K) ≠ 0 := by
    intro h
    have := congrArg ι h
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at this
    omega
  obtain ⟨hz0, hroot⟩ := Stacks.EtaleCohomology.isRoot_div_charpoly_of_isPerfPair hFG hqK ι hz
  have h := hG _ hroot
  rw [map_natCast, norm_div, Complex.norm_natCast] at h
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < q))
  rw [div_le_iff₀ hzpos] at h
  have hsq : (q : ℝ) = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

/-- **`finrank H¹ = 2` from Poincaré duality.**  If `V = H¹(C°_k̄, 𝓛)` is in perfect pairing with
`W = H¹_c(C°_k̄, 𝓛^∨)` and `dim W = 2`, then `dim V = 2`. -/
theorem finrank_eq_of_isPerfPair' {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {B : V →ₗ[K] W →ₗ[K] K} [B.IsPerfPair]
    (hW : finrank K W = 2) : finrank K V = 2 := by
  have e : V ≃ₗ[K] Dual K W := B.toPerfPair
  rw [e.finrank_eq, Subspace.dual_finrank_eq, hW]

/-- **Instantiation of `FibreH1Data` from the three cohomological inputs**.  Given
* `V_c = H¹_c(𝓛)`, `W = H¹_c(𝓛^∨)` of dimension `2` with Frobenii `F_c`, `G`,
* `V = H¹(𝓛)` in perfect pairing `B` with `W`, `B (F v) (G w) = q B v w` (Poincaré duality,
  `exists_isPerfPair_representationCurve`),
* an injective equivariant forget-supports map `j : V_c → V` (B2b),
* `weightBound` for `𝓛` on `V_c` and for `𝓛^∨` on `W` (both `≤ q^{1/2}`),

we get `FibreH1Data` of weight `q^{1/2}`; `finrank V = 2` and `weights_ge` follow from the pairing.
-/
def FibreH1Data.ofPerfPair {K : Type*} [Field K] (ι : K →+* ℂ) {Vc V W : Type}
    [AddCommGroup Vc] [Module K Vc] [FiniteDimensional K Vc]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hVc : finrank K Vc = 2) (hW : finrank K W = 2)
    {B : V →ₗ[K] W →ₗ[K] K} [B.IsPerfPair]
    (Fc : End K Vc) (F : End K V) (G : End K W) (j : Vc →ₗ[K] V)
    (hj : Function.Injective j) (hjF : ∀ v, j (Fc v) = F (j v))
    (q : ℕ) (hq : 1 < q) (hFG : ∀ v w, B (F v) (G w) = (q : K) * B v w)
    (hG : ∀ w : ℂ, (G.charpoly.map ι).IsRoot w → ‖w‖ ≤ Real.sqrt q)
    (hle : ∀ z : ℂ, (Fc.charpoly.map ι).IsRoot z → ‖z‖ ≤ Real.sqrt q) :
    FibreH1Data K ι (Real.sqrt q) where
  Vc := Vc
  V := V
  finrank_Vc := hVc
  finrank_V := finrank_eq_of_isPerfPair' (B := B) hW
  Fc := Fc
  F := F
  j := j
  equivariant := hjF
  inj := hj
  weights_ge := weights_ge_of_isPerfPair ι F G q hq hFG hG
  weights_le := hle

/-- **B2b, linear algebra.**  If `V_c → V` sits in an exact sequence `A → V_c → V` with `A = ⊕_x
𝓛^{I_x}`
(the local terms) mapping onto the kernel, and `A = 0` (no inertia invariants), then `j` is
injective. -/
theorem injective_of_ker_le_range {A Vc V : Type*} [AddCommGroup A] [Module K A] [AddCommGroup Vc]
    [Module K Vc] [AddCommGroup V] [Module K V] (d : A →ₗ[K] Vc) (j : Vc →ₗ[K] V)
    (hker : LinearMap.ker j ≤ LinearMap.range d) (hA : ∀ a : A, a = 0) : Function.Injective j := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro v hv
  obtain ⟨a, rfl⟩ := hker hv
  simp [hA a]

/-- **Rank one: nontrivial on a subgroup ⇒ no invariants.**  If a rank-one representation
`τ : Γ →* GL₁(F)` is nontrivial on some element of a subgroup `H` (e.g. the inertia group at a
place), then `H` has no nonzero invariant vector.  This is the linear-algebra step of leaf
`L1.B2b-ii`: the
Kummer sheaf of `χ(w) χ̄(w-1) χ̄(rw-1)` has nontrivial tame inertia character at `0, 1, 1/r, ∞`. -/
theorem invariants_matrixRepresentation_eq_bot_of_rank_one {F Γ : Type*} [Field F] [Group Γ]
    (τ : Γ →* Matrix.GeneralLinearGroup (Fin 1) F) (H : Subgroup Γ) (h : Γ) (hH : h ∈ H)
    (hne : τ h ≠ 1) :
    Representation.invariants
      ((Stacks.EtaleCohomology.matrixRepresentation τ).comp H.subtype) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Representation.mem_invariants] at hv
  have h1 := hv ⟨h, hH⟩
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype,
    Stacks.EtaleCohomology.matrixRepresentation_apply] at h1
  have h0 : ((τ h : Matrix (Fin 1) (Fin 1) F) 0 0 - 1) * v 0 = 0 := by
    have := congrFun h1 0
    simp [Matrix.mulVec, dotProduct] at this
    linear_combination this
  have hne' : ((τ h : Matrix (Fin 1) (Fin 1) F) 0 0 - 1) ≠ 0 := by
    intro h2
    apply hne
    ext i j
    fin_cases i; fin_cases j
    simp
    linear_combination h2
  have hv0 : v 0 = 0 := by simpa [hne'] using h0
  rw [Submodule.mem_bot]
  funext i
  fin_cases i
  exact hv0

section LocalTerms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
    Stacks.EtaleCohomology Stacks.Frobenius Matrix

universe u

variable (B : BigEtaleSite.{u}) (V : B.Scheme) (ℓ : ℕ)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B V.1 V.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian V.1] [Fact ℓ.Prime] [ConnectedSpace V.1] [IrreducibleSpace V.1] [IsAffine V.1]
  (k : Type u) [Field k] [Finite k] (f : V.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar]
  [IsCurve kbar (pullback.snd (Over.mk j.toBase).hom (specAlgebraMap k kbar))]
  [Smooth (pullback.snd (Over.mk j.toBase).hom (specAlgebraMap k kbar))]
  (p : ℕ) [Fact p.Prime] [CharP k p] (hℓp : ℓ ≠ p)
  (L Ω : Type u) [Field L] [Field Ω]
  [Algebra (V.1.residueField (genericPoint V.1)) L]
  [IsSepClosure (V.1.residueField (genericPoint V.1)) L]
  [Algebra L Ω] [Algebra (V.1.residueField (genericPoint V.1)) Ω]
  [IsScalarTower (V.1.residueField (genericPoint V.1)) L Ω] [IsAlgClosed Ω]
  [Algebra.IsAlgebraic (V.1.residueField (genericPoint V.1)) Ω]

include hℓp in
/-- **Leaf `L1.B2b-ii(c)`: local terms killed for a rank-one sheaf with nontrivial inertia.**
If `τ : π₁(V) → GL₁(ℚ_ℓ)` is continuous and at every place `(A, P)` at infinity some element of the
inertia group has `τ h ≠ 1` (for the Kummer sheaf of `χ(w) χ̄(w-1) χ̄(rw-1)`, this is the
nontriviality of the tame character at `0, 1, 1/r, ∞`, leaves `B2b-ii(a),(b)`), then one power of
`ℓ` kills the local terms of `ℱ_τ`.  This is `exists_localTermsKilledBy_of_smooth` with the
invariants discharged by
`invariants_matrixRepresentation_eq_bot_of_rank_one`; the forget-supports kernel then vanishes
rationally. -/
theorem exists_localTermsKilledBy_of_rank_one_nontrivial_inertia
    (h : LAdicSheaf.LocalTermsSmoothBoundaryStalkInput.{u})
    (τ : EtaleFundamentalGroup V.1 ((algebraicClosureGeometricPoint
      (V.1.residueField (genericPoint V.1)) Ω).map (V.1.fromSpecResidueField (genericPoint V.1)))
        →* GL (Fin 1) ℚ_[ℓ]) (hτ : Continuous τ)
    (hnt : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
      [Algebra A (V.1.residueField (genericPoint V.1))]
      [IsFractionRing A (V.1.residueField (genericPoint V.1))] [Algebra A L]
      [IsScalarTower A (V.1.residueField (genericPoint V.1)) L]
      (P : Ideal (integralClosure A L)) [P.IsMaximal],
      (∃ a : Γ(V.1, ⊤), (V.1.evaluation ⊤ (genericPoint V.1) trivial).hom a ∉
        Set.range (algebraMap A (V.1.residueField (genericPoint V.1)))) →
      ∃ g ∈ Stacks.FundamentalGroup.curvePointInertia V.1 L Ω A P, τ g ≠ 1) :
    ∃ K : ℕ, LAdicSheaf.LocalTermsKilledBy B V ℓ f j kbar
      (LAdicSheaf.representationSheaf B V _ τ hτ) K := by
  refine LAdicSheaf.exists_localTermsKilledBy_of_smooth B V ℓ k f j kbar p hℓp L Ω 1 h τ hτ ?_
  intro A _ _ _ _ _ _ _ P _ ha
  obtain ⟨g, hg, hne⟩ := hnt A P ha
  exact invariants_matrixRepresentation_eq_bot_of_rank_one τ _ g hg hne

end LocalTerms

end Abstract

section Assembly

variable {p : ℕ} [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

/-- **2 × 2 purity from the determinant.**  If every complex eigenvalue of a `2 × 2` matrix `A` has
`‖z‖ ≤ s` and `‖ι (det A)‖ = s²`, then every eigenvalue has `‖z‖ = s` (the two roots multiply to
`det A`). -/
theorem norm_eq_of_norm_det {K : Type*} [Field K] [CharZero K] (ι : K →+* ℂ)
    (A : Matrix (Fin 2) (Fin 2) K) (s : ℝ) (hs : 0 ≤ s)
    (hle : ∀ z : ℂ, (A.charpoly.map ι).IsRoot z → ‖z‖ ≤ s) (hdet : ‖ι A.det‖ = s ^ 2) :
    ∀ z : ℂ, (A.charpoly.map ι).IsRoot z → ‖z‖ = s := by
  intro z hz
  have hroot : z ^ 2 - ι A.trace * z + ι A.det = 0 := by
    rw [Matrix.charpoly_fin_two] at hz
    simpa [Polynomial.IsRoot, Polynomial.eval_map] using hz
  have hw : (ι A.trace - z) ^ 2 - ι A.trace * (ι A.trace - z) + ι A.det = 0 := by
    linear_combination hroot
  have hwroot : (A.charpoly.map ι).IsRoot (ι A.trace - z) := by
    rw [Matrix.charpoly_fin_two]
    simpa [Polynomial.IsRoot, Polynomial.eval_map] using hw
  have hprod : z * (ι A.trace - z) = ι A.det := by linear_combination -hroot
  have h1 := hle _ hwroot
  have h2 : ‖z‖ * ‖ι A.trace - z‖ = s ^ 2 := by rw [← norm_mul, hprod, hdet]
  refine le_antisymm (hle z hz) ?_
  by_contra hlt
  rw [not_le] at hlt
  have : ‖z‖ * ‖ι A.trace - z‖ ≤ ‖z‖ * s := by gcongr
  nlinarith [norm_nonneg z, norm_nonneg (ι A.trace - z)]

/-- The lift of `χ` to `𝔽_{p^{2N}}` is the norm-lift of its lift to `𝔽_{p^N}` along any embedding
`φ`
(transitivity of norms, `Algebra.norm_norm`). -/
theorem liftChar_two_mul_eq_normChar (χ : MulChar (ZMod p) ℂ) {N : ℕ}
    (φ : GaloisField p N →+* GaloisField p (2 * N)) :
    letI := φ.toAlgebra
    liftChar χ (2 * N) = normChar (liftChar χ N) (GaloisField p (2 * N)) := by
  classical
  letI := φ.toAlgebra
  haveI : IsScalarTower (ZMod p) (GaloisField p N) (GaloisField p (2 * N)) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      simpa using DFunLike.congr_fun (Subsingleton.elim
          (algebraMap (ZMod p) (GaloisField p (2 * N)))
        ((algebraMap (GaloisField p N) (GaloisField p (2 * N))).comp
            (algebraMap (ZMod p) (GaloisField p N)))) x
  haveI : FiniteDimensional (GaloisField p N) (GaloisField p (2 * N)) := Module.Finite.of_finite
  ext a
  rw [liftChar_apply_unit, normChar_apply]
  have hn : Algebra.norm (GaloisField p N) (a : GaloisField p (2 * N)) ≠ 0 := by
    rw [Ne, Algebra.norm_eq_zero_iff]; exact a.ne_zero
  have := liftChar_apply_unit χ N (Units.mk0 _ hn)
  simp only [Units.val_mk0] at this
  rw [this, Algebra.norm_norm]

/-- `[𝔽_{p^{2N}} : 𝔽_{p^N}] = 2` for any embedding. -/
theorem finrank_galoisField_two_mul {N : ℕ} (hN : 1 ≤ N)
    (φ : GaloisField p N →+* GaloisField p (2 * N)) :
    letI := φ.toAlgebra
    Module.finrank (GaloisField p N) (GaloisField p (2 * N)) = 2 := by
  letI := φ.toAlgebra
  have h := Module.natCard_eq_pow_finrank (K := GaloisField p N) (V := GaloisField p (2 * N))
  rw [GaloisField.card p (2 * N) (by omega), GaloisField.card p N (by omega), ← pow_mul] at h
  have h2 := Nat.pow_right_injective (Fact.out : p.Prime).two_le h
  have h3 : N * 2 = N * Module.finrank (GaloisField p N) (GaloisField p (2 * N)) := by
    simpa [mul_comm] using h2
  exact (Nat.eq_of_mul_eq_mul_left (by omega) h3).symm

/-- **Leaf `L1.B` (purity).**  Any rank-two `ρ` with the traces of `- I_χ` is pointwise pure of
weight `1`:
`det ρ(Frob_x) = (I_q(x)² + I_{q²}(x))/2` has absolute value `q` (Jacobi sum,
`norm_fibreSum_sq_add`), and the
eigenvalues are `≤ q^{1/2}` (they are those of `F_c` on the fibre `H¹_c`, `exists_fibreH1cData`). -/
theorem isPureWeightOne_of_hasFibreTraces (ι : ℚ_[ℓ] →+* ℂ) [Fact (ℓ ≠ p)] (hdiv : p - 1 ∣ ℓ - 1)
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1)
    (g : (ZMod p)[X]) [Fact (g ≠ 0)]
    (ρ : EtaleFundamentalGroup (lineScheme p g) (lineBase g) →* Matrix.GeneralLinearGroup (Fin 2)
        ℚ_[ℓ])
    (h : HasFibreTraces ℓ ι χ g ρ) : IsPureWeightOne ℓ ι g ρ := by
  intro N hN x z hz
  obtain ⟨x', φ, hφ, hF⟩ := exists_lineFrob_sq hN x
  obtain ⟨D, hD1, hD2⟩ := exists_fibreH1cData ℓ ι hdiv χ hχ g hN x x' φ hφ
  have h1 := h N hN x
  have h2 := h (2 * N) (by omega) x'
  rw [hF, map_pow, Units.val_pow_eq_pow_val, pow_two] at h2
  set A : Matrix (Fin 2) (Fin 2) ℚ_[ℓ] := (ρ (lineFrob x) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) with hA
  have hs : 0 ≤ Real.sqrt ((p : ℝ) ^ N) := Real.sqrt_nonneg _
  -- the upper bound transfers from `F_c` (same charpoly)
  have hle : ∀ z : ℂ, (A.charpoly.map ι).IsRoot z → ‖z‖ ≤ Real.sqrt ((p : ℝ) ^ N) := by
    let b : Basis (Fin 2) ℚ_[ℓ] D.Vc := finBasisOfFinrankEq ℚ_[ℓ] D.Vc D.finrank_Vc
    have hAc : A.charpoly = D.Fc.charpoly := by
      rw [← LinearMap.charpoly_toMatrix D.Fc b]
      refine (charpoly_eq_of_trace_eq _ _ ?_ ?_).symm
      · apply ι.injective
        rw [← LinearMap.trace_eq_matrix_trace ℚ_[ℓ] b, hD1, h1]
      · apply ι.injective
        rw [← LinearMap.toMatrix_mul, ← LinearMap.trace_eq_matrix_trace ℚ_[ℓ] b, hD2, h2]
    rw [hAc]; exact D.weights_le
  refine norm_eq_of_norm_det ι A _ hs hle ?_ z hz
  -- `det A = (I₁² + I₂)/2` and `‖I₁² + I₂‖ = 2 p^N`
  classical
  letI := φ.toAlgebra
  letI : Fintype (GaloisField p N) := Fintype.ofFinite _
  letI : Fintype (GaloisField p (2 * N)) := Fintype.ofFinite _
  have hd2 : (2 : ℚ_[ℓ]) * A.det = A.trace ^ 2 - (A * A).trace := by
    simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hdι : ι A.det = (fibreSum (liftChar χ N) x.1 ^ 2 + fibreSum (liftChar χ (2 * N)) x'.1) / 2 :=
      by
    have := congrArg ι hd2
    rw [map_mul, map_sub, map_pow, h1, h2, map_ofNat] at this
    rw [eq_div_iff two_ne_zero]
    linear_combination this
  have hχ' : liftChar χ N ≠ 1 := by
    intro hc
    apply hχ
    ext c
    obtain ⟨u, hu⟩ := FiniteField.unitsMap_norm_surjective (ZMod p) (GaloisField p N) c
    have := liftChar_apply_unit χ N u
    rw [hc, MulChar.one_apply (u.isUnit)] at this
    rw [MulChar.one_apply c.isUnit, ← hu]
    exact this.symm
  have hfr : Module.finrank (GaloisField p N) (GaloisField p (2 * N)) = 2 :=
    finrank_galoisField_two_mul hN φ
  have hxx : x'.1 = algebraMap (GaloisField p N) (GaloisField p (2 * N)) x.1 := hφ.symm
  have key := norm_fibreSum_sq_add (K := GaloisField p N) (L := GaloisField p (2 * N)) hfr hχ'
    x.2.1 x.2.2.1
  rw [← liftChar_two_mul_eq_normChar χ φ, ← hxx] at key
  have hcard : (Fintype.card (GaloisField p N) : ℝ) = (p : ℝ) ^ N := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p N (by omega)]; push_cast; rfl
  rw [hcard] at key
  rw [hdι, norm_div, key, Real.sq_sqrt (by positivity)]
  simp

/-- **Target of node L1** (BLUEPRINT-CS.md §5): the lisse rank-two sheaf `G = R¹π_! 𝓛_χ` as a
continuous representation `ρ_G : π₁(U_g) → GL₂(ℚ_ℓ)` of a dense open `U_g ⊆ T'`, with `Tr
ρ_G(Frob_r) = - I_χ(r)` and
pointwise purity of weight `1`. -/
theorem exists_fibreSheaf (ι : ℚ_[ℓ] →+* ℂ) [Fact (ℓ ≠ p)] (hdiv : p - 1 ∣ ℓ - 1)
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) :
    ∃ (g : (ZMod p)[X]) (_ : Fact (g ≠ 0)) (ρ : EtaleFundamentalGroup (lineScheme p g) (lineBase g)
        →*
        Matrix.GeneralLinearGroup (Fin 2) ℚ_[ℓ]),
      Continuous ρ ∧ HasFibreTraces ℓ ι χ g ρ ∧ IsPureWeightOne ℓ ι g ρ := by
  obtain ⟨g, hg, ρ, hc, ht⟩ := exists_traceRep ℓ ι hdiv χ hχ
  exact ⟨g, hg, ρ, hc, ht, isPureWeightOne_of_hasFibreTraces ℓ ι hdiv χ hχ g ρ ht⟩

end Assembly

end DirichletWeylBound.CharSum
