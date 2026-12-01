module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.PsdAux
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.KernelPSD
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedDoubleIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedContinuity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteIndexDomainIntegral

set_option maxSynthPendingDepth 3

/-!
# POS-PSD: positive semidefiniteness of `M = θ ∘ θ*`

Math (BLUEPRINT-POS.md, step 1): `⟪F, M F⟫ = ‖θ*F‖²`-type identity by Fubini; absolute convergence from the cusp
decay of `F` (`AllCuspDecay`) and the kernel majorants (`TernaryThetaAffineEvenLift.integrable_pairing`,
`AffineEvenFullNorm.integrable_mass`, `ScalarThetaCompactAdjoint.gramKernel`, `ActualAffineFullNorm.evenMass_gram`).
References: Katok–Sarnak 1993 §§2–4; Shintani 1975; Niwa 1975.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex MeasureTheory Set Filter CongruenceSubgroup
open HyperbolicQuotient TernaryThetaPrincipalDomain EffectiveNebentypus AutomorphicLaplacian CompactQuotientL2
open AffineCompactAdjoint (evenWeight oddWeight)
open scoped InnerProductSpace

variable {q : ℕ} [NeZero q]

/-- Scalar kernel transform of `κ` is `coveringDegree` times the Shintani lift. -/
theorem kernelTransform_eq (D : KernelData q) (F : ℍ → ℂ) (τ : ℍ) :
    kernelTransform (volume.restrict (domain (q*q))) D.κ F τ =
      (coveringDegree (q*q) : ℂ) * shintani D F τ := by
  have : (coveringDegree (q*q) : ℂ) ≠ 0 := by exact_mod_cast (coveringDegree_pos (q*q)).ne'
  simp only [kernelTransform, shintani]
  rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]

/-- Joint integrability of the affine double integrand (the affine kernel is a component of the projected one). -/
theorem maff_integrable (χ : DirichletCharacter ℂ q) (b : Bool) (F : ℍ → ℂ) (hF : RegularRep q F) :
    Integrable (fun p : ℍ × ℍ =>
      star (F p.1) * (((kernelData χ b).ω p.2 : ℂ) * (kernelData χ b).κ p.1 p.2 *
        star (kernelTransform (volume.restrict (domain (q*q))) (kernelData χ b).κ F p.2)))
      ((volume.restrict (domain (q*q))).prod (volume.restrict ModularGroup.fdo)) := by
  have hc : ((coveringDegree (q*q) : ℕ) : ℂ) = star ((coveringDegree (q*q) : ℕ) : ℂ) := by simp
  have key : ∀ (G : ℍ → ℂ) (κ : ℍ → ℍ → ℂ) (ω : ℍ → ℝ),
      (∀ τ, shintani (⟨ω, κ⟩ : KernelData q) F τ = G τ) →
      (fun p : ℍ × ℍ => star (F p.1) * ((ω p.2 : ℂ) * κ p.1 p.2 *
        star (kernelTransform (volume.restrict (domain (q*q))) κ F p.2))) =
      fun p => (coveringDegree (q*q) : ℂ) * (star (F p.1) * ((ω p.2 : ℂ) * star (G p.2) * κ p.1 p.2)) := by
    intro G κ ω hG
    funext p
    rw [kernelTransform_eq (⟨ω, κ⟩ : KernelData q), hG, star_mul', ← hc]
    ring
  cases b
  · have hc' := fun r => TernaryThetaAffineProjectedContinuity.even (q*q) F hF.continuous hF.decay r
    have hr := fun r => TernaryThetaAffineProjectedDecay.even_rapid (q*q) F hF.continuous hF.decay
      hF.integrable hF.mean r
    have hi := (TernaryThetaAffineProjectedDoubleIntegral.integrable_density false (q*q)
      (TernaryThetaAffineIndex.residueIndex (q*q)) F
      (TernaryThetaAffineProjectedLifts.even (q*q) F (TernaryThetaAffineIndex.residueIndex (q*q)))
      hF.continuous hF.decay (hc' _) (hr _)).swap.const_mul (coveringDegree (q*q) : ℂ)
    rw [key _ (kernelData χ false).κ (kernelData χ false).ω (fun τ => shintani_eq_component χ false F τ)]
    refine hi.congr (Filter.Eventually.of_forall fun p => ?_)
    have hk : TernaryThetaAffineEvenFinite.normalized χ p.1 p.2 =
        TernaryThetaAffineProjectedKernels.even (q*q) (TernaryThetaAffineIndex.residueIndex (q*q)) p.1 p.2 :=
      kernelData_eq_component χ false p.1 p.2
    simp only [kernelData] at hk ⊢
    rw [hk]
    rfl
  · have hc' := fun r => TernaryThetaAffineProjectedContinuity.odd (q*q) F hF.continuous hF.decay r
    have hr := fun r => TernaryThetaAffineProjectedDecay.odd_rapid (q*q) F hF.continuous hF.decay
      hF.integrable hF.mean r
    have hi := (TernaryThetaAffineProjectedDoubleIntegral.integrable_density true (q*q)
      (TernaryThetaAffineIndex.residueIndex (q*q)) F
      (TernaryThetaAffineProjectedLifts.odd (q*q) F (TernaryThetaAffineIndex.residueIndex (q*q)))
      hF.continuous hF.decay (hc' _) (hr _)).swap.const_mul (coveringDegree (q*q) : ℂ)
    rw [key _ (kernelData χ true).κ (kernelData χ true).ω (fun τ => shintani_eq_component χ true F τ)]
    refine hi.congr (Filter.Eventually.of_forall fun p => ?_)
    have hk : TernaryThetaAffineOddFinite.normalized χ p.1 p.2 =
        TernaryThetaAffineProjectedKernels.odd (q*q) (TernaryThetaAffineIndex.residueIndex (q*q)) p.1 p.2 :=
      kernelData_eq_component χ true p.1 p.2
    simp only [kernelData] at hk ⊢
    rw [hk]
    rfl

/-- **PSD, affine form (exact existing mass).**  For a regular `F` (`RegularRep`: continuous, `AllCuspDecay`,
cuspidal mean zero — needed so that `θ*F` is rapidly decaying),
`∫_{domain (q*q)} conj (F z) * Maff F z = coveringDegree * ∫_{fdo} ω |θ*F|²`.
Proof: abstract Fubini positivity (`integral_conj_mul_kernelOp`), the kernel transform being `coveringDegree * θ*F`. -/
theorem maff_psd (χ : DirichletCharacter ℂ q) (b : Bool) (F : ℍ → ℂ) (hF : RegularRep q F) :
    ∫ z in domain (q*q), star (F z) * Maff (kernelData χ b) F z =
      (coveringDegree (q*q) : ℂ) *
        ((∫ τ in ModularGroup.fdo, (kernelData χ b).ω τ * ‖shintani (kernelData χ b) F τ‖^2 : ℝ) : ℂ) := by
  have hc0 : (coveringDegree (q*q) : ℂ) ≠ 0 := by exact_mod_cast (coveringDegree_pos (q*q)).ne'
  have hc : ((coveringDegree (q*q) : ℕ) : ℂ) = star ((coveringDegree (q*q) : ℕ) : ℂ) := by simp
  have h := integral_conj_mul_kernelOp (volume.restrict (domain (q*q))) (volume.restrict ModularGroup.fdo)
    (kernelData χ b).κ (kernelData χ b).ω F (maff_integrable χ b F hF)
  have hop : ∀ z, kernelOp (volume.restrict (domain (q*q))) (volume.restrict ModularGroup.fdo)
      (kernelData χ b).κ (kernelData χ b).ω F z = (coveringDegree (q*q) : ℂ) * Maff (kernelData χ b) F z := by
    intro z
    simp only [kernelOp, Maff, kernelTransform_eq, star_mul', ← hc]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    ring
  have hn : ∀ τ, ‖kernelTransform (volume.restrict (domain (q*q))) (kernelData χ b).κ F τ‖ =
      (coveringDegree (q*q) : ℝ) * ‖shintani (kernelData χ b) F τ‖ := by
    intro τ
    rw [kernelTransform_eq, norm_mul]
    simp
  simp only [hop, hn] at h
  have h2 : ∀ τ, (kernelData χ b).ω τ * ((coveringDegree (q*q) : ℝ) * ‖shintani (kernelData χ b) F τ‖) ^ 2
      = (coveringDegree (q*q) : ℝ)^2 * ((kernelData χ b).ω τ * ‖shintani (kernelData χ b) F τ‖^2) := fun τ => by ring
  simp only [h2, integral_const_mul] at h
  apply mul_left_cancel₀ hc0
  have h3 : ∫ x in domain (q*q), star (F x) * ((coveringDegree (q*q) : ℂ) * Maff (kernelData χ b) F x) =
      (coveringDegree (q*q) : ℂ) * ∫ z in domain (q*q), star (F z) * Maff (kernelData χ b) F z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    ring
  rw [← h3, h]
  push_cast
  ring

/-- The mass of the affine lift of the Gauss twist, by parity (`ActualAffineFullNorm.evenMass/oddMass`). -/
def affineMass (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val) : Bool → ℝ
  | false => ActualAffineFullNorm.evenMass χ u lam he
  | true => ActualAffineFullNorm.oddMass χ u lam he

/-- For the Gauss twist: `⟪F, Maff F⟫ = affineMass` (Hilbert inner product carries `coveringDegree⁻¹`).
Uses `maff_psd`, `shintani_even/odd`, `TernaryThetaAffineEvenLift.actual` (definition) and
`ActualAffineFullNorm.evenMass_gram/oddMass_gram`. -/
theorem maff_psd_twist (χ : DirichletCharacter ℂ q) (b : Bool)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
    (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    ∫ z in domain (q*q), star (OriginalGaussTwist.function χ u lam he z) *
        Maff (kernelData χ b) (OriginalGaussTwist.function χ u lam he) z =
      (coveringDegree (q*q) : ℂ) * (affineMass χ u lam he b : ℂ) := by
  rw [maff_psd χ b _ (gaussTwist_regular χ u lam he hc)]
  congr 2
  cases b
  · show (∫ τ in ModularGroup.fdo, evenWeight τ * ‖shintani (kernelData χ false)
        (OriginalGaussTwist.function χ u lam he) τ‖^2) = ActualAffineFullNorm.evenMass χ u lam he
    rw [shintani_even]
    rfl
  · show (∫ τ in ModularGroup.fdo, oddWeight τ * ‖shintani (kernelData χ true)
        (OriginalGaussTwist.function χ u lam he) τ‖^2) = ActualAffineFullNorm.oddMass χ u lam he
    rw [shintani_odd]
    rfl

/-- Positivity of `∫_{domain} conj F · Mvec F` for a regular `F`: the ported adjoint formula. -/
theorem integral_star_mul_Mvec_nonneg (b : Bool) (F : ℍ → ℂ) (hF : RegularRep q F) :
    ∃ r : ℝ, 0 ≤ r ∧ (coveringDegree (q*q) : ℂ)⁻¹ * ∫ z in domain (q*q), star (F z) * Mvec (q := q) b F z
      = (r : ℂ) := by
  cases b
  · have hc := fun r => TernaryThetaAffineProjectedContinuity.even (q*q) F hF.continuous hF.decay r
    have hr := fun r => TernaryThetaAffineProjectedDecay.even_rapid (q*q) F hF.continuous hF.decay
      hF.integrable hF.mean r
    have h := TernaryThetaAffineProjectedAdjoint.even_adjoint (q*q) F hF.continuous hF.decay
      (TernaryThetaAffineProjectedLifts.even (q*q) F) hc hr
    refine ⟨FiniteVectorPetersson.mass false (TernaryThetaAffineProjectedLifts.even (q*q) F),
      FiniteVectorPetersson.mass_nonneg false _, ?_⟩
    rw [← FiniteVectorPetersson.pair_self false (TernaryThetaAffineProjectedLifts.even (q*q) F), h]
    rfl
  · have hc := fun r => TernaryThetaAffineProjectedContinuity.odd (q*q) F hF.continuous hF.decay r
    have hr := fun r => TernaryThetaAffineProjectedDecay.odd_rapid (q*q) F hF.continuous hF.decay
      hF.integrable hF.mean r
    have h := TernaryThetaAffineProjectedAdjoint.odd_adjoint (q*q) F hF.continuous hF.decay
      (TernaryThetaAffineProjectedLifts.odd (q*q) F) hc hr
    refine ⟨FiniteVectorPetersson.mass true (TernaryThetaAffineProjectedLifts.odd (q*q) F),
      FiniteVectorPetersson.mass_nonneg true _, ?_⟩
    rw [← FiniteVectorPetersson.pair_self true (TernaryThetaAffineProjectedLifts.odd (q*q) F), h]
    rfl

/-- **PSD for the full operator** (what the final argument actually uses).
`⟪f, Mop b f⟫ = coveringDegree⁻¹ * ∫_{domain} conj f · Mvec f = ∫_{fdo} ω_b(τ) Σ_r ‖θ*f_r(τ)‖² dμ ≥ 0`
for cusp vectors `f` with a regular representative `F` (`IsRegTest`; the assembly applies this to
`twistVec B k`, see `twistVec_regular`).  Proof: `Mop_represents`, the finite-index scaling
`FiniteIndexDomainIntegral.integral_subgroup`, and the ported adjoint formula
`TernaryThetaAffineProjectedAdjoint.even_adjoint/odd_adjoint` with `G = θ*F`
(`FiniteVectorPetersson.pair_self`, `mass_nonneg`). -/
theorem mop_psd (b : Bool) (f : DomainL2 (q*q))
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)))
    (F : ℍ → ℂ) (hF : IsRegTest q F) (hev : DeltaEigenAE q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f
      =ᵐ[volume.restrict (domain (q*q))] F) :
    ∃ r : ℝ, 0 ≤ r ∧ ⟪f, Mop b f⟫_ℂ = (r : ℂ) := by
  obtain ⟨r, hr, hpos⟩ := integral_star_mul_Mvec_nonneg b F hF.2.toRegularRep
  refine ⟨r, hr, ?_⟩
  rw [← hpos]
  have hA1 := CuspidalZeroMode.representative_ae_domain (1 : DirichletCharacter ℂ (q*q)) f
  have hA2 := CuspidalZeroMode.representative_ae_domain (1 : DirichletCharacter ℂ (q*q)) (Mop b f)
  have hau1 := CuspidalZeroMode.representative_automorphic (1 : DirichletCharacter ℂ (q*q)) f
  have hau2 := CuspidalZeroMode.representative_automorphic (1 : DirichletCharacter ℂ (q*q)) (Mop b f)
  have hM := Mop_represents b hf hF hev hrep
  generalize CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f = R at *
  generalize CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (Mop b f) = R' at *
  -- Hilbert inner product as an integral of representatives
  have hinner : ⟪f, Mop b f⟫_ℂ = ∫ z in gamma0Domain (q*q), star (R z) * R' z := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hA1, hA2] with z h1 h2
    rw [h1, h2]
    simp [mul_comm]
  have hint : IntegrableOn (fun z => star (R z) * R' z) (gamma0Domain (q*q)) := by
    have := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f (Mop b f)
    refine this.congr ?_
    filter_upwards [hA1, hA2] with z h1 h2
    rw [h1, h2]
    simp [mul_comm]
  have hinv : ∀ g : effectiveGamma0 (q*q), ∀ z : ℍ, star (R (g • z)) * R' (g • z) = star (R z) * R' z := by
    intro g z
    rw [hau1, hau2]
    have hn : ‖character (1 : DirichletCharacter ℂ (q*q)) g‖ = 1 := norm_character _ g
    have h1 : star (character (1 : DirichletCharacter ℂ (q*q)) g) * character (1 : DirichletCharacter ℂ (q*q)) g = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
    calc _ = (star (character (1 : DirichletCharacter ℂ (q*q)) g) * character (1 : DirichletCharacter ℂ (q*q)) g)
          * (star (R z) * R' z) := by simp only [star_mul']; ring
      _ = _ := by rw [h1, one_mul]
  haveI : ((group (q*q)).subgroupOf (effectiveGamma0 (q*q))).FiniteIndex :=
    ⟨(coveringDegree_pos (q*q)).ne'⟩
  have hscale := FiniteIndexDomainIntegral.integral_subgroup (effectiveGamma0 (q*q)) (group (q*q))
    (group_le (q*q)) (fun z => star (R z) * R' z) hinv hint
  have hdom : ∫ z in domain (q*q), star (R z) * R' z =
      ∫ z in domain (q*q), star (F z) * Mvec (q := q) b F z := by
    refine integral_congr_ae ?_
    filter_upwards [hrep, hM] with z h1 h2
    rw [h1, h2, Mvec_congr_ae_domain b hrep.symm]
  rw [hinner, ← hdom]
  change _ = (coveringDegree (q*q) : ℂ)⁻¹ * ∫ z in subgroupDomain (group (q*q)), star (R z) * R' z
  rw [hscale]
  have : (coveringDegree (q*q) : ℂ) ≠ 0 := by exact_mod_cast (coveringDegree_pos (q*q)).ne'
  change _ = (coveringDegree (q*q) : ℂ)⁻¹ * ((coveringDegree (q*q) : ℂ) * _)
  rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]
  rfl

end DirichletWeylBound.POS
