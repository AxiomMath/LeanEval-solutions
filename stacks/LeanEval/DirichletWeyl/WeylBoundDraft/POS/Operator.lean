module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Abstract
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualAffineFullNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineOddLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaAffineOddLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineVectorInverse
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedLifts
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedAdjoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientGreen
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.DomainOfSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.AeDomain

set_option maxSynthPendingDepth 3

/-!
# POS skeleton, part A: kernel data, Shintani lift `θ*`, Shimura-type operator `M`

Skeleton for node POS-A of `BLUEPRINT-POS.md` (positivity of `M = θ ∘ θ*`).  Definitions and statements only;
the sorried constructions/lemmas are posted as board subtasks of.

Conventions (all taken from the ported files):
* `domain (q*q)` (`TernaryThetaPrincipalDomain`) is a fundamental domain for the *principal* image group
  `group (q*q)`; `coveringDegree (q*q)` is its relative index over `effectiveGamma0 (q*q)`.
  Hence `∫_{domain (q*q)} = coveringDegree (q*q) * ∫_{gamma0Domain (q*q)}` for Γ₀(q²)-invariant integrands,
  and the Hilbert inner product of `DomainL2 (q*q) = Lp ℂ 2 (volume.restrict (gamma0Domain (q*q)))` is
  `coveringDegree⁻¹ * ∫_{domain (q*q)} conj f * g`.
* `ModularGroup.fdo` is the open SL₂(ℤ) fundamental domain used for the τ-integral.
* `star = conj` on `ℂ`; `inner ℂ f g = ∫ conj f * g` (Mathlib convention, linear in the second slot).
* Parities are indexed by `b : Bool`: `false` = even character `χ(-1)=1` (kernel weight `√Im τ`),
  `true` = odd character `χ(-1)=-1` (kernel weight `(√Im τ)⁻¹`, odd coset kernel with `Im τ ^ (3/2)`).

References: Katok–Sarnak, *Heegner points, cycles and Maass forms*, Israel J. Math. 84 (1993) §§2–4;
Niwa, Nagoya Math. J. 56 (1975); Shintani, Nagoya Math. J. 58 (1975);
Duke–Imamoḡlu–Tóth, arXiv:2203.00704.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex MeasureTheory Set Filter CongruenceSubgroup
open TernaryThetaPrincipalDomain EffectiveNebentypus AutomorphicLaplacian CompactQuotientL2 HyperbolicQuotient
open AffineCompactAdjoint (evenWeight oddWeight)
open scoped InnerProductSpace

variable {q : ℕ} [NeZero q]

/-- The sign `χ(-1)` attached to the parity index `b`: `false ↦ 1`, `true ↦ -1`. -/
def sgn : Bool → ℤ
  | false => 1
  | true => -1

/-- Kernel datum for one parity of the character: the τ-weight `ω` and the (frozen, affine) theta kernel
`κ z τ` in `(z, τ)`.  Even `χ(-1)=1`: `(√Im τ, TernaryThetaAffineEvenFinite.normalized χ)`.
Odd `χ(-1)=-1`: `((√Im τ)⁻¹, TernaryThetaAffineOddFinite.normalized χ)` (see `oddWeight`). -/
structure KernelData (q : ℕ) where
  /-- the τ-weight -/
  ω : ℍ → ℝ
  /-- the scalar (affine) kernel in `(z, τ)` -/
  κ : ℍ → ℍ → ℂ

/-- Affine kernel datum by parity. -/
def kernelData (χ : DirichletCharacter ℂ q) : Bool → KernelData q
  | false => ⟨evenWeight, TernaryThetaAffineEvenFinite.normalized χ⟩
  | true => ⟨oddWeight, TernaryThetaAffineOddFinite.normalized χ⟩

/-- Shintani lift of an arbitrary level-`q²` function:
`θ*F(τ) = coveringDegree⁻¹ ∫_{domain (q*q)} conj (F z) κ(z,τ) dμ(z)`. -/
def shintani (D : KernelData q) (F : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (coveringDegree (q*q) : ℂ)⁻¹ * ∫ z in domain (q*q), star (F z) * D.κ z τ

/-- The lift is literally the existing one (unfold `TernaryThetaAffineEvenLift.lift/integral/pairing`). -/
theorem shintani_even (χ : DirichletCharacter ℂ q) (F : ℍ → ℂ) :
    shintani (kernelData χ false) F = TernaryThetaAffineEvenLift.lift χ F := by
  funext τ
  simp [shintani, kernelData, TernaryThetaAffineEvenLift.lift, TernaryThetaAffineEvenLift.integral, TernaryThetaAffineEvenLift.pairing]

/-- Odd analogue of `shintani_even`. -/
theorem shintani_odd (χ : DirichletCharacter ℂ q) (F : ℍ → ℂ) :
    shintani (kernelData χ true) F = TernaryThetaAffineOddLift.lift χ F := by
  funext τ
  simp [shintani, kernelData, TernaryThetaAffineOddLift.lift, TernaryThetaAffineOddDomainPairing.integral, TernaryThetaAffineOddPairing.pairing]

/-- The **affine (frozen) Shimura operator** `M F (z) = ∫_{fdo} ω(τ) κ(z,τ) conj(θ*F(τ)) dμ(τ)`.
Linear in `F` (θ*F is antilinear, then conjugated).  Only a positivity device: the fdo-truncated single
affine component is NOT equivariant; the equivariance statements use the vector operator `Mvec`. -/
def Maff (D : KernelData q) (F : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∫ τ in ModularGroup.fdo, (D.ω τ : ℂ) * D.κ z τ * star (shintani D F τ)

/-- The index set of the **projected vector theta kernel** (`TernaryThetaAffineProjectedKernels`, level `N = q²`):
residues of the refined rectangular discriminant.  Route decision (notes/POS-EQUIV.md, finding F1): the
projected kernel carries all the ported infrastructure (Δ-intertwining, prime Hecke identities, unitary Weil law,
the Shimura-direction operator `AffineVectorInverse` and the adjoint formula), so `Mvec` is built from it. -/
abbrev VecIndex (q : ℕ) : Type :=
  TernaryThetaRectangularDiscriminant.Residues (TernaryThetaAffineCoordinates.width (q*q))
    (TernaryThetaAffineCoordinates.period (q*q))

/-- **Full (vector-valued) Shintani lift** `θ*F = (θ*F_r)_r` for the parity index `b`
(`TernaryThetaAffineProjectedLifts.even/odd` at level `q²`). -/
def shintaniVec : Bool → (ℍ → ℂ) → VecIndex q → ℍ → ℂ
  | false, F, r, τ => TernaryThetaAffineProjectedLifts.even (q*q) F r τ
  | true, F, r, τ => TernaryThetaAffineProjectedLifts.odd (q*q) F r τ

/-- **Full Shimura-type operator** `M_b F(z) = θ(θ*F)(z) = ∫_{fdo} ω_b(τ) Σ_r conj(θ*F_r(τ)) Θ_r(z,τ) dμ(τ)`
(`AffineVectorInverse.even/odd` applied to the vector lift; `ω_b = evenWeight` resp. `oddWeight`).
Linear in `F` (θ* is antilinear, then conjugated). -/
def Mvec : Bool → (ℍ → ℂ) → ℍ → ℂ
  | false, F, z => AffineVectorInverse.even (q*q) (shintaniVec false F) z
  | true, F, z => AffineVectorInverse.odd (q*q) (shintaniVec true F) z

/-- The frozen affine kernel is the `residueIndex` component of the projected vector kernel (ported). -/
theorem kernelData_eq_component (χ : DirichletCharacter ℂ q) (b : Bool) (z τ : ℍ) :
    (kernelData χ b).κ z τ = match b with
      | false => TernaryThetaAffineProjectedKernels.even (q*q) (TernaryThetaAffineIndex.residueIndex (q*q)) z τ
      | true => TernaryThetaAffineProjectedKernels.odd (q*q) (TernaryThetaAffineIndex.residueIndex (q*q)) z τ := by
  cases b
  · exact (TernaryThetaAffineProjectedKernels.even_affine χ z τ).symm
  · exact (TernaryThetaAffineProjectedKernels.odd_affine χ z τ).symm

/-- **Affine lift through the vector lift**: the affine Shintani lift is the `residueIndex` component of the
vector lift.  This is what lets SPLIT (`ActualAffineCentralCoefficient.even/odd`) be read through `Mvec`. -/
theorem shintani_eq_component (χ : DirichletCharacter ℂ q) (b : Bool) (F : ℍ → ℂ) (τ : ℍ) :
    shintani (kernelData χ b) F τ = shintaniVec b F (TernaryThetaAffineIndex.residueIndex (q*q)) τ := by
  cases b
  · rw [shintani_even]; exact (TernaryThetaAffineProjectedLifts.even_affine χ F τ).symm
  · rw [shintani_odd]; exact (TernaryThetaAffineProjectedLifts.odd_affine χ F τ).symm

/-- (A) `Mvec b F` is `Γ₀(q²)`-invariant for every `F` (from `AffineVectorInverse.{even,odd}_invariant`). -/
theorem Mvec_equivariant (b : Bool) (F : ℍ → ℂ) (g : effectiveGamma0 (q*q)) (z : ℍ) :
    Mvec (q := q) b F (g • z) =
      EffectiveNebentypus.character (1 : DirichletCharacter ℂ (q*q)) g * Mvec (q := q) b F z := by
  obtain ⟨a, rfl⟩ := gamma0Projection_surjective (q*q) g
  rw [EffectiveNebentypus.character_projection, ClassicalTwistCuspMeans.trivial_nebentypus, one_mul,
    gamma0Projection_smul]
  cases b
  · exact AffineVectorInverse.even_invariant _ a z
  · exact AffineVectorInverse.odd_invariant _ a z

/-- The vector Shintani lift only depends on the a.e.-class of the source on the principal domain. -/
theorem shintaniVec_congr_ae (b : Bool) {F F' : ℍ → ℂ}
    (h : F =ᵐ[volume.restrict (domain (q*q))] F') : shintaniVec (q := q) b F = shintaniVec b F' := by
  funext r τ
  cases b
  · simp only [shintaniVec, TernaryThetaAffineProjectedLifts.even]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h] with z hz
    rw [hz]
  · simp only [shintaniVec, TernaryThetaAffineProjectedLifts.odd]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h] with z hz
    rw [hz]

theorem Mvec_congr_ae_domain (b : Bool) {F F' : ℍ → ℂ}
    (h : F =ᵐ[volume.restrict (domain (q*q))] F') : Mvec (q := q) b F = Mvec (q := q) b F' := by
  funext z
  cases b <;> simp only [Mvec] <;> rw [shintaniVec_congr_ae _ h]

theorem shintaniVec_smul (b : Bool) (c : ℂ) (F : ℍ → ℂ) :
    shintaniVec (q := q) b (c • F) = (starRingEnd ℂ c) • shintaniVec b F := by
  funext r τ
  cases b
  · simp only [shintaniVec, TernaryThetaAffineProjectedLifts.even, Pi.smul_apply, smul_eq_mul]
    simp_rw [star_mul', Complex.star_def, mul_assoc]
    rw [integral_const_mul]; ring
  · simp only [shintaniVec, TernaryThetaAffineProjectedLifts.odd, Pi.smul_apply, smul_eq_mul]
    simp_rw [star_mul', Complex.star_def, mul_assoc]
    rw [integral_const_mul]; ring

theorem Mvec_smul (b : Bool) (c : ℂ) (F : ℍ → ℂ) :
    Mvec (q := q) b (c • F) = c • Mvec (q := q) b F := by
  funext z
  cases b
  · simp only [Mvec, AffineVectorInverse.even, shintaniVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Finset.mul_sum, star_mul', Complex.star_def, Complex.conj_conj]
    refine Finset.sum_congr rfl fun r _ => by ring
  · simp only [Mvec, AffineVectorInverse.odd, shintaniVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Finset.mul_sum, star_mul', Complex.star_def, Complex.conj_conj]
    refine Finset.sum_congr rfl fun r _ => by ring

/-- A function `F : ℍ → ℂ` to which the ported smooth-lift theory applies at level `q²`:
continuous, cusp decay at every cusp, and `∫_{domain} conj F = 0` (cuspidality), which makes the projected
Shintani lift rapidly decaying (`TernaryThetaAffineProjectedDecay`). -/
structure RegularRep (q : ℕ) [NeZero q] (F : ℍ → ℂ) : Prop where
  continuous : Continuous F
  decay : TernaryThetaDomainPairing.AllCuspDecay F
  integrable : IntegrableOn (fun z => star (F z)) (domain (q*q))
  mean : (∫ z in domain (q*q), star (F z)) = 0

/-- **Cuspidal regular representative**: a `RegularRep` that is moreover `Γ₀(q²)`-invariant and has
vanishing horocycle means at *every* cusp (`∫_{x∈[0,q²)} G(σ•(x+iy)) dx = 0` for all `σ ∈ SL₂(ℤ)`, `y > 0`).
This is exactly what the vanishing of all isotropic orbit periods of the theta lift needs
(`TernaryThetaIsotropicPeriods.nonzero_orbit_period`, `ActualThetaIsotropicPeriods.zero_frequency_coefficient`),
hence what exponential (rather than merely rapid) decay of `θ*G` at the cusps requires
(`shintaniVec_expDecay`). Cusp forms satisfy it (`twistVec_regular'`). -/
structure CuspRegularRep (q : ℕ) [NeZero q] (F : ℍ → ℂ) : Prop extends RegularRep q F where
  gamma0_inv : ∀ γ ∈ CongruenceSubgroup.Gamma0 (q*q), ∀ z : ℍ, F (γ • z) = F z
  cusp_mean : ∀ σ : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ (y : ℝ) (hy : 0 < y),
    (∫ x in Set.Ico (0 : ℝ) ((q*q : ℕ) : ℝ), F (σ • TernaryThetaKernelCoefficient.horizontal y hy x)) = 0

instance (q : ℕ) [NeZero q] (F : ℍ → ℂ) : Coe (CuspRegularRep q F) (RegularRep q F) := ⟨CuspRegularRep.toRegularRep⟩

/-- A **smooth test function**: smooth on the upper half plane (as a function of `x + iy`; `ContDiff` on all of `ℂ`
would be unsatisfiable, `ofComplex` being constant off `ℍ`), `Γ₀(q²)`-invariant, and `F`, `Δ F`, and the hyperbolic gradient of `F`
decay exponentially at every cusp. -/
def IsTestFun (F : ℍ → ℂ) : Prop :=
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (CompactQuotientGreen.coord F) CompactPoincareSeries.upper ∧
  (∀ (γ : effectiveGamma0 (q*q)) (z : ℍ), F (γ • z) = F z) ∧
  TernaryThetaDomainPairing.AllCuspDecay F ∧
  TernaryThetaDomainPairing.AllCuspDecay (CompactQuotientGreen.Delta F) ∧
  TernaryThetaDomainPairing.AllCuspDecay (hypGradNorm F)

/-- A test function is invariant under `Γ₀(q²)` (as a subgroup of `SL₂(ℤ)`). -/
theorem IsTestFun.gamma0_inv {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) :
    ∀ γ ∈ CongruenceSubgroup.Gamma0 (q*q), ∀ z, F (γ • z) = F z := by
  intro γ hγ z
  have := hF.2.1 (gamma0Projection (q*q) ⟨γ, hγ⟩) z
  rwa [gamma0Projection_smul] at this

/-- The **regular class** (POS refactor): a function that is both a smooth test function (`IsTestFun`) and a
`CuspRegularRep` (a `RegularRep` with `Γ₀(q²)`-invariance and vanishing horocycle means at all cusps, so that the
Shintani lift decays exponentially, `shintaniVec_expDecay`). -/
def IsRegTest (q : ℕ) [NeZero q] (F : ℍ → ℂ) : Prop := IsTestFun (q := q) F ∧ CuspRegularRep q F

/-- `F` is a (nonzero-eigenvalue) Laplace eigenfunction a.e. on the principal domain: `Δ F = λ F` with `λ ≠ 0`.
This is the hypothesis under which the constant-term argument (`cuspSplit_coeffs_zero_of_eigen`) shows that
`Mvec b F` decays at the cusps. -/
def DeltaEigenAE (q : ℕ) [NeZero q] (F : ℍ → ℂ) : Prop :=
  ∃ lam : ℂ, lam ≠ 0 ∧ CompactQuotientGreen.Delta F =ᵐ[volume.restrict (domain (q*q))] lam • F

/-- `F` is a regular representative (a `Δ`-eigenfunction) of the cusp vector `f`, with `Mvec b F ∈ L²`. -/
def MopWitness (b : Bool) (f : DomainL2 (q*q)) (F : ℍ → ℂ) : Prop :=
  f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)) ∧
  (IsRegTest q F ∧ DeltaEigenAE q F) ∧
  CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f
    =ᵐ[volume.restrict (domain (q*q))] F ∧
  MemLp (Mvec (q := q) b F) 2 (volume.restrict (gamma0Domain (q*q)))

/-- **The Shimura-type operator on the regular class** (POS refactor): `Mop b f = [Mvec b F]` if `f` is a
cusp vector with a regular representative `F` (the choice of `F` is irrelevant, `Mop_ae_of_witness`), and `0`
otherwise.  No boundedness on `DomainL2` is claimed; only the values on the regular class (in particular on the
finite-dimensional joint eigenspace `V`) are used. -/
def Mop (b : Bool) (f : DomainL2 (q*q)) : DomainL2 (q*q) := by
  classical
  exact if h : ∃ F, MopWitness b f F then h.choose_spec.2.2.2.toLp (Mvec (q := q) b h.choose) else 0

/-- `Mop b f` is represented (a.e. on the principal domain) by `Mvec b F` for any witness `F`. -/
theorem Mop_ae_of_witness (b : Bool) {f : DomainL2 (q*q)} {F : ℍ → ℂ} (hF : MopWitness b f F) :
    CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (Mop b f)
      =ᵐ[volume.restrict (domain (q*q))] Mvec (q := q) b F := by
  classical
  have h : ∃ F, MopWitness b f F := ⟨F, hF⟩
  have hM : Mop b f = h.choose_spec.2.2.2.toLp (Mvec (q := q) b h.choose) := by
    unfold Mop; rw [dif_pos h]
  have hae : F =ᵐ[volume.restrict (domain (q*q))] h.choose :=
    hF.2.2.1.symm.trans h.choose_spec.2.2.1
  have hE : Mvec (q := q) b h.choose = Mvec (q := q) b F := (Mvec_congr_ae_domain b hae).symm
  rw [← hE]
  have h2 : ((Mop b f : DomainL2 (q*q)) : ℍ → ℂ) =ᵐ[volume.restrict (gamma0Domain (q*q))]
      Mvec (q := q) b h.choose := by
    rw [hM]; exact h.choose_spec.2.2.2.coeFn_toLp
  have h1 := (EquivariantDomainL2.ae_domain_iff (character (1 : DirichletCharacter ℂ (q*q)))
    (CuspidalZeroMode.representative_automorphic _ _) (fun g z => Mvec_equivariant b h.choose g z)).mp
    ((CuspidalZeroMode.representative_ae_domain _ _).trans h2)
  exact ae_restrict_of_ae h1

/-- The Gauss twist `F = u ⊗ χ` (`OriginalGaussTwist.function`) as an element of `DomainL2 (q*q)`.
It is constructed (via `ClassicalTwistL2.actual`: continuity + level + cusp decay ⟹ `MemLp`) when `u` is
cuspidal; for non-cuspidal `u` the junk value `0` is used (the Fricke smooth representative is then not
related to `u`). -/
def twistL2 (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val) : DomainL2 (q*q) := by
  classical
  exact if hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ then
    (ClassicalTwistL2.actual χ u lam he hc).toLp (OriginalGaussTwist.function χ u lam he) else 0

/-- `twistL2` represents the Gauss twist (a.e. on the principal domain).  NOTE: the cuspidality hypothesis
`hc` was added to the skeleton statement: without it the Fricke representative is junk. -/
theorem twistL2_represents (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
    (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (twistL2 χ u lam he)
      =ᵐ[volume.restrict (domain (q*q))] OriginalGaussTwist.function χ u lam he := by
  have h : twistL2 χ u lam he = (ClassicalTwistL2.actual χ u lam he hc).toLp
      (OriginalGaussTwist.function χ u lam he) := by
    unfold twistL2; rw [dif_pos hc]
  rw [h]
  have := (EquivariantDomainL2.ae_domain_iff (character (1 : DirichletCharacter ℂ (q*q)))
    (CuspidalZeroMode.representative_automorphic _ _)
    (ClassicalTwistCuspidal.automorphic χ u lam he hc)).mp
    ((CuspidalZeroMode.representative_ae_domain _ _).trans
      (ClassicalTwistL2.actual χ u lam he hc).coeFn_toLp)
  exact ae_restrict_of_ae this

theorem twistL2_mem_cusp (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
    (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    twistL2 χ u lam he ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)) := by
  unfold twistL2; rw [dif_pos hc]
  exact ClassicalTwistCuspidal.cusp_vector χ u lam he hc

end DirichletWeylBound.POS
