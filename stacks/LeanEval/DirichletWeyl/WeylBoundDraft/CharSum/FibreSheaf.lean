module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreForm
public import Mathlib.NumberTheory.MulChar.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveLineDivisorDegree.ResidueDegree
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
public import StacksFrontier.AlgebraicGeometry.Curves.AffineLineBasicOpenCurve
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.StalksTestMaps
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The lisse rank-two sheaf `G = R¹π_! 𝓛_χ` of the Petrow–Young family (BLUEPRINT-CS-L1.md)

Statement skeleton (all `sorry`, each with a task; see `BLUEPRINT-CS-L1.md` for the proof route) of
BLUEPRINT-CS.md node **L1**.

Over `𝔽_p` let `X' = {(r, w) : r (r-1) w (w-1) (r w - 1) ≠ 0}` and `π : X' → T'`, `(r, w) ↦ r`,
`T' = 𝔸¹ ∖ {0, 1}` (the point `∞` is removed by working with `𝔸¹`).  The fibre over `r` is
`𝔸¹ ∖ {0, 1, 1/r}`, carrying the Kummer sheaf of `χ(w) χ̄(w-1) χ̄(rw-1)`.  For a *nonprincipal*
`χ : (ZMod p)ˣ → ℂ` all four local characters of the fibre (`0, 1, 1/r, ∞`) are nontrivial, so
`R⁰π_! = R²π_! = 0` and `G := R¹π_!` has rank `2` and `Tr(Frob_r | G) = - I(r)` on `𝔽_{q}`-points,
where
`I(r) = fibreSum χ r` (`WeylBoundDraft.CharSum.FibreForm`).

We state the existence of a dense open `U_g = D(r (r-1) g) ⊆ 𝔸¹` (`g ≠ 0`) and of a continuous
representation `ρ_G` of `π₁(U_g)` with these traces, together with pointwise purity of weight `1`.

The set-up (`lineRing`, `lineScheme`, `LinePoint`, `lineFrob`) follows the `j`-line set-up of
`RamanujanPeterssonDraft.Geometric.Setup`, which in turn is built on
`Stacks.EtaleCohomology.geometricFrobeniusFamily`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum

section Setup

variable (p : ℕ) [Fact p.Prime]

/-- `r (r - 1) g ∈ 𝔽_p[r]`: the equation of the complement of the open `U_g ⊆ 𝔸¹`. -/
abbrev lineDisc (g : (ZMod p)[X]) : (ZMod p)[X] :=
  Polynomial.X * (Polynomial.X - 1) * g

/-- `𝔽_p[r][1 / (r (r-1) g)]`, the coordinate ring of `U_g = D(r (r-1) g) ⊆ T'`. -/
abbrev lineRing (g : (ZMod p)[X]) : Type := Localization.Away (lineDisc p g)

/-- `U_g = D(r (r-1) g) ⊆ 𝔸¹_{𝔽_p}`. -/
abbrev lineScheme (g : (ZMod p)[X]) : Scheme := Spec (.of (lineRing p g))

/-- The structure morphism `U_g ⟶ Spec 𝔽_p`. -/
abbrev lineHom (g : (ZMod p)[X]) : lineScheme p g ⟶ Spec (.of (ZMod p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (lineRing p g)))

/-- The big étale site containing `U_g`. -/
abbrev lineSite (g : (ZMod p)[X]) : BigEtaleSite.{0} := BigEtaleSite.containing (lineScheme p g)

/-- `U_g` as an object of `lineSite p g`. -/
abbrev lineObj (g : (ZMod p)[X]) : (lineSite p g).Scheme :=
  ⟨lineScheme p g, BigEtaleSite.contains_containing _⟩

variable {p}

theorem lineDisc_ne_zero {g : (ZMod p)[X]} (hg : g ≠ 0) : lineDisc p g ≠ 0 :=
  mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero
    (by simpa using Polynomial.X_sub_C_ne_zero (1 : ZMod p))) hg

instance isDomain_lineRing {g : (ZMod p)[X]} [hg : Fact (g ≠ 0)] : IsDomain (lineRing p g) :=
  Stacks.GenericFiniteEtale.isDomain_away (ZMod p) (lineDisc_ne_zero hg.out)

/-- `U_g → Spec 𝔽_p` is smooth of relative dimension one. -/
instance smoothOfRelativeDimension_lineHom (g : (ZMod p)[X]) [Fact (g ≠ 0)] :
    SmoothOfRelativeDimension 1 (lineHom p g) :=
  Stacks.GenericFiniteEtale.smoothOfRelativeDimension_specMap_away (ZMod p) (lineDisc p g)

instance locallyOfFiniteType_lineHom (g : (ZMod p)[X]) [Fact (g ≠ 0)] :
    LocallyOfFiniteType (lineHom p g) :=
  haveI : Smooth (lineHom p g) := SmoothOfRelativeDimension.smooth 1 _
  inferInstance

/-- A geometric base point of `U_g`. -/
def lineBase (g : (ZMod p)[X]) [Fact (g ≠ 0)] : GeometricPoint (lineScheme p g) :=
  (lineScheme p g).algClosedPoint (Classical.arbitrary _)

/-- The points `r ∈ U_g(𝔽_{p^N})`: `r (r-1) g(r) ≠ 0`. -/
abbrev LinePoint (g : (ZMod p)[X]) (N : ℕ) : Type :=
  {r : GaloisField p N // r ≠ 0 ∧ r ≠ 1 ∧ (g.map (algebraMap (ZMod p) (GaloisField p N))).eval r ≠
      0}

theorem isUnit_lineDisc_eval {g : (ZMod p)[X]} {N : ℕ} (r : LinePoint g N) :
    IsUnit ((lineDisc p g).eval₂ (algebraMap (ZMod p) (GaloisField p N)) r.1) := by
  obtain ⟨r, h0, h1, hg⟩ := r
  rw [isUnit_iff_ne_zero]
  have hg' : (g.eval₂ (algebraMap (ZMod p) (GaloisField p N)) r) ≠ 0 := by
    rwa [← Polynomial.eval_map]
  simp only [lineDisc, eval₂_mul, eval₂_X, eval₂_sub, eval₂_one]
  exact mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.2 h1)) hg'

/-- The evaluation `𝔽_p[r][1/(r(r-1)g)] → 𝔽_{p^N}`, `r ↦ r` (after the `j`-line set-up of
`RamanujanPeterssonDraft.Geometric.Setup`). -/
def lineEval {g : (ZMod p)[X]} {N : ℕ} (r : LinePoint g N) : lineRing p g →+* GaloisField p N :=
  IsLocalization.Away.lift (lineDisc p g)
    (g := Polynomial.eval₂RingHom (algebraMap (ZMod p) (GaloisField p N)) r.1)
    (isUnit_lineDisc_eval r)

/-- The point of `U_g` below `r ∈ U_g(𝔽_{p^N})`: the kernel of `r ↦ r`. -/
def linePt {g : (ZMod p)[X]} {N : ℕ} (r : LinePoint g N) : lineScheme p g :=
  ⟨RingHom.ker (lineEval r), RingHom.ker_isPrime _⟩

/-- Task `L1.a`: the point below `r` is closed (copy of `jLinePt_mem_closedPoints`). -/
theorem linePt_mem_closedPoints {g : (ZMod p)[X]} {N : ℕ} (r : LinePoint g N) :
    linePt r ∈ closedPoints (lineScheme p g) := by
  haveI : Finite (GaloisField p N) := inferInstance
  haveI : (RingHom.ker (lineEval r)).IsPrime := RingHom.ker_isPrime _
  have hmax : (RingHom.ker (lineEval r)).IsMaximal := by
    haveI : IsDomain (lineRing p g ⧸ RingHom.ker (lineEval r)) :=
      Ideal.Quotient.isDomain _
    haveI : Finite (lineRing p g ⧸ RingHom.ker (lineEval r)) :=
      Finite.of_injective _ (RingHom.kerLift_injective (lineEval r))
    haveI := Fintype.ofFinite (lineRing p g ⧸ RingHom.ker (lineEval r))
    exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal ⟨_, ‹_›⟩).2 hmax

/-- The closed point of `U_g` below `r ∈ U_g(𝔽_{p^N})`. -/
def lineClosed {g : (ZMod p)[X]} {N : ℕ} (r : LinePoint g N) : closedPoints (lineScheme p g) :=
  ⟨linePt r, linePt_mem_closedPoints r⟩

/-- The Frobenius element of `π₁(U_g)` at `r ∈ U_g(𝔽_{p^N})`: `Fr_y ^ (N / deg y)`, `y` the closed
point
below `r` (cf. `RamanujanPeterssonDraft.Geometric.jLineFrob`). -/
def lineFrob {g : (ZMod p)[X]} [Fact (g ≠ 0)] {N : ℕ} (r : LinePoint g N) :
    EtaleFundamentalGroup (lineScheme p g) (lineBase g) :=
  geometricFrobeniusFamily (lineHom p g) (lineBase g) (lineClosed r) ^
    (N / residueDegree (lineHom p g) (linePt r))

/-- The lift of a character of `𝔽_p^×` to `𝔽_{p^N}^×` by the norm (Hasse–Davenport lift): the
character by
which `Frob_{𝔽_{p^N}}` acts on the Kummer torsor `z^{p-1} = f`, namely `χ(f^{(q-1)/(p-1)}) = χ(Nm
f)`. -/
def liftChar {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (N : ℕ) : MulChar (GaloisField p N) ℂ
    :=
  MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (Algebra.norm (ZMod p) (S := GaloisField p N))))

theorem lineFrob_def {g : (ZMod p)[X]} [Fact (g ≠ 0)] {N : ℕ} (r : LinePoint g N) :
    lineFrob r = geometricFrobeniusFamily (lineHom p g) (lineBase g) (lineClosed r) ^
      (N / residueDegree (lineHom p g) (linePt r)) := rfl

@[simp] theorem lineClosed_val {g : (ZMod p)[X]} {N : ℕ} (r : LinePoint g N) :
    (lineClosed r).1 = linePt r := rfl

theorem liftChar_apply_unit {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (N : ℕ)
    (u : (GaloisField p N)ˣ) : liftChar χ N u = χ (Algebra.norm (ZMod p) (u : GaloisField p N)) :=
        by
  unfold liftChar
  rw [MulChar.ofUnitHom_coe]
  simp [MulChar.coe_toUnitHom]

/-- Over `𝔽_{p^1} ≅ ℤ/p` the norm lift is the character itself: `liftChar χ 1 x = χ (e x)`. -/
theorem liftChar_one_apply {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (x : GaloisField p 1) :
    liftChar χ 1 x = χ (GaloisField.equivZmodP (p := p) x) := by
  have hN : ∀ x : GaloisField p 1, Algebra.norm (ZMod p) x = GaloisField.equivZmodP (p := p) x :=
    fun x => by
      rw [← Algebra.norm_eq_of_algEquiv (GaloisField.equivZmodP (p := p)) x, Algebra.norm_self]
      rfl
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [liftChar_apply_unit, hN]
  · have : ¬ IsUnit (GaloisField.equivZmodP (p := p) x) := fun h =>
      hx (by simpa using h.map (GaloisField.equivZmodP (p := p)).symm.toRingEquiv)
    rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ this]

end Setup

variable {p : ℕ} [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

open scoped Classical in
/-- `ρ` has the traces of the fibre sums: `Tr ρ(Frob_r) = - I_{χ_N}(r)` for every `r ∈
U_g(𝔽_{p^N})`, all `N ≥ 1`,
where `I_{χ_N}(r) = Σ_w χ_N(w) χ̄_N(w-1) χ̄_N(rw-1)` with `χ_N = liftChar χ N` (sign `(-1)^1` of
`R¹`). -/
def HasFibreTraces (ι : ℚ_[ℓ] →+* ℂ) (χ : MulChar (ZMod p) ℂ) (g : (ZMod p)[X]) [Fact (g ≠ 0)]
    {r : ℕ}
    (ρ : EtaleFundamentalGroup (lineScheme p g) (lineBase g) →* Matrix.GeneralLinearGroup (Fin r)
        ℚ_[ℓ]) : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ x : LinePoint g N, haveI : Fintype (GaloisField p N) := Fintype.ofFinite _
    ι (Matrix.trace (ρ (lineFrob x) : Matrix (Fin r) (Fin r) ℚ_[ℓ])) =
      - fibreSum (liftChar χ N) x.1

/-- `ρ` is pointwise pure of weight `1`: every Frobenius eigenvalue at `r ∈ U_g(𝔽_{p^N})` has
absolute value
`(p^N)^{1/2}`.  (Deligne's `HasDeligneConclusions` is the statement for the twist by `p^{-1/2}`; see
the blueprint.) -/
def IsPureWeightOne (ι : ℚ_[ℓ] →+* ℂ) (g : (ZMod p)[X]) [Fact (g ≠ 0)] {r : ℕ}
    (ρ : EtaleFundamentalGroup (lineScheme p g) (lineBase g) →* Matrix.GeneralLinearGroup (Fin r)
        ℚ_[ℓ]) : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ x : LinePoint g N, ∀ z : ℂ,
    (((ρ (lineFrob x) : Matrix (Fin r) (Fin r) ℚ_[ℓ]).charpoly).map ι).IsRoot z → ‖z‖ = Real.sqrt
        ((p : ℝ) ^ N)

section Squaring

instance ker_lineEval_isMaximal {g : (ZMod p)[X]} {N : ℕ} (x : LinePoint g N) :
    (RingHom.ker (lineEval x)).IsMaximal :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal (linePt x)).1 (linePt_mem_closedPoints x)

instance asIdeal_linePt_isMaximal {g : (ZMod p)[X]} {N : ℕ} (x : LinePoint g N) :
    (linePt x).asIdeal.IsMaximal := ker_lineEval_isMaximal x

/-- `lineEval x` as an `𝔽_p`-algebra map. -/
def lineEvalAlg {g : (ZMod p)[X]} {N : ℕ} (x : LinePoint g N) :
    lineRing p g →ₐ[ZMod p] GaloisField p N :=
  { lineEval x with
    commutes' := fun r => congrFun (congrArg DFunLike.coe
      (RingHom.ext_zmod ((lineEval x).comp (algebraMap (ZMod p) (lineRing p g)))
        (algebraMap (ZMod p) (GaloisField p N)))) r }

theorem residueDegree_linePt_eq {g : (ZMod p)[X]} {N : ℕ} (x : LinePoint g N) :
    letI := Ideal.Quotient.field (RingHom.ker (lineEval x))
    residueDegree (lineHom p g) (linePt x) =
      Module.finrank (ZMod p) (lineRing p g ⧸ RingHom.ker (lineEval x)) := by
  let eL := Stacks.Chow.quotientEquivResidueFieldSpec (CommRingCat.of (lineRing p g)) (linePt x)
  letI : Algebra (ZMod p) ((lineScheme p g).residueField (linePt x)) :=
    (fieldToResidue (lineHom p g) (linePt x)).hom.toAlgebra
  symm
  exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl (ZMod p)) eL (RingHom.ext_zmod _ _)

theorem residueDegree_linePt_dvd {g : (ZMod p)[X]} {N : ℕ} (hN : 1 ≤ N) (x : LinePoint g N) :
    residueDegree (lineHom p g) (linePt x) ∣ N := by
  letI : Field (lineRing p g ⧸ RingHom.ker (lineEval x)) :=
    Ideal.Quotient.field (RingHom.ker (lineEval x))
  have hK : Module.finrank (ZMod p) (GaloisField p N) = N := GaloisField.finrank p (by omega)
  have hinj : Function.Injective (Ideal.Quotient.liftₐ (RingHom.ker (lineEval x)) (lineEvalAlg x)
      (fun a ha => ha)) := RingHom.kerLift_injective _
  haveI : Finite (lineRing p g ⧸ RingHom.ker (lineEval x)) := Finite.of_injective _ hinj
  rw [residueDegree_linePt_eq x]
  let ψ : (lineRing p g ⧸ RingHom.ker (lineEval x)) →ₐ[ZMod p] GaloisField p N :=
    Ideal.Quotient.liftₐ _ (lineEvalAlg x) (fun a ha => ha)
  have := FiniteField.nonempty_algHom_iff_finrank_dvd.1 ⟨ψ⟩
  rwa [hK] at this

theorem lineEval_comp_eq {g : (ZMod p)[X]} {N M : ℕ} (x : LinePoint g N) (y : LinePoint g M)
    (φ : GaloisField p N →ₐ[ZMod p] GaloisField p M) (h : φ x.1 = y.1) :
    lineEval y = (φ : GaloisField p N →+* GaloisField p M).comp (lineEval x) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (lineDisc p g))
    (Polynomial.ringHom_ext (fun a => ?_) ?_)
  · have := RingHom.ext_zmod
      (((lineEval y).comp (algebraMap (ZMod p)[X] (lineRing p g))).comp Polynomial.C)
      (((φ : GaloisField p N →+* GaloisField p M).comp ((lineEval x).comp
        (algebraMap (ZMod p)[X] (lineRing p g)))).comp Polynomial.C)
    exact congrFun (congrArg DFunLike.coe this) a
  · simp only [RingHom.comp_apply]
    simp [lineEval, IsLocalization.Away.lift, IsLocalization.lift_eq, h]

/-- **Squaring of Frobenius (API).**  A point `x ∈ U_g(𝔽_{p^N})` viewed in `U_g(𝔽_{p^{2N}})`
(via a
field embedding `φ`) has `lineFrob x' = lineFrob x ^ 2`. -/
theorem exists_lineFrob_sq {g : (ZMod p)[X]} [Fact (g ≠ 0)] {N : ℕ} (hN : 1 ≤ N) (x : LinePoint g N) :
    ∃ (x' : LinePoint g (2 * N)) (φ : GaloisField p N →+* GaloisField p (2 * N)),
      φ x.1 = x'.1 ∧ lineFrob x' = lineFrob x ^ 2 := by
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p)
    (K := GaloisField p N) (L := GaloisField p (2 * N))
    (by rw [GaloisField.finrank p (by omega), GaloisField.finrank p (by omega)]; exact
      dvd_mul_left _ _)
  obtain ⟨v, h0, h1, hg⟩ := x
  let x' : LinePoint g (2 * N) := ⟨φ v, by simpa using h0,
      fun h => h1 (φ.injective (by simpa using h)),
    by
      rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply]
      rw [Polynomial.eval_map_algebraMap] at hg
      simpa using hg⟩
  set x : LinePoint g N := ⟨v, h0, h1, hg⟩ with hxdef
  have hev := lineEval_comp_eq x x' φ rfl
  have hker : RingHom.ker (lineEval x') = RingHom.ker (lineEval x) := by
    rw [hev]
    exact RingHom.ker_comp_of_injective _ φ.injective
  have hpt : linePt x' = linePt x := PrimeSpectrum.ext hker
  have hcl : lineClosed x' = lineClosed x := Subtype.ext hpt
  have hd := residueDegree_linePt_dvd hN x
  refine ⟨x', (φ : GaloisField p N →+* GaloisField p (2 * N)), rfl, ?_⟩
  rw [lineFrob_def, lineFrob_def, hcl, hpt, ← pow_mul, Nat.mul_div_assoc _ hd, mul_comm]

end Squaring

end DirichletWeylBound.CharSum
