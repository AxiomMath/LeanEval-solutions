module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.DeltaMvecU
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.GreenFdo

set_option maxSynthPendingDepth 3

/-!
# Green's identity on `fdo` for the projected lift `projectU ∘ θ*F` (U4)

The copy of `POS/Equiv/GreenFdo.lean` for the lift family `shintaniVecU b F = projectU ∘ θ*F`: it obeys the same
Weil `T`/`S` laws (`T_projectU`, `S_projectU`), is `C²` (finite sum of the `liftPl`), so `GreenFlux.flux_of_laws`
applies verbatim.  The only new analytic input is the cusp-flux decay `flux_decayU`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Unit
open UpperHalfPlane GreenFlux DirichletWeylBound.POS DirichletWeylBound.POS.GreenFdo
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates MeasureTheory

variable {q : ℕ} [NeZero q]

/-- The planar lift family `y ↦ (projectU θ*F)_r(y)`. -/
def liftPlU (b : Bool) (F : ℍ → ℂ) : VecIndex q → ℂ → ℂ := fun r => planar (shintaniVecU (q := q) b F r)

lemma liftPlU_contDiffOn (b : Bool) {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) (r : VecIndex q) :
    ContDiffOn ℝ 2 (liftPlU b F r) upper := by
  have e : liftPlU (q := q) b F r = fun y => ∑ s, projectU (q*q) (Pi.single s 1) r *
      planar (shintaniVec (q := q) b F s) y := by
    funext y
    exact shintaniVecU_eq_sum b F r _
  rw [e]
  exact ContDiffOn.sum fun s _ => contDiffOn_const.mul (liftPl_contDiffOn b hF s)

/-- The `T`-law of the projected lift. -/
lemma shintaniVecU_T (b : Bool) (F : ℍ → ℂ) (r : VecIndex q) (τ : ℍ) :
    shintaniVecU (q := q) b F r (TernaryThetaCosetTranslation.translate τ) =
      TernaryThetaAffineSourceSpace.T (q*q) (fun s => shintaniVecU (q := q) b F s τ) r := by
  have h : (fun s => shintaniVec (q := q) b F s (TernaryThetaCosetTranslation.translate τ)) =
      TernaryThetaAffineSourceSpace.T (q*q) (fun s => shintaniVec (q := q) b F s τ) := by
    funext s
    cases b
    · exact TernaryThetaAffineProjectedLifts.even_T _ F s τ
    · exact TernaryThetaAffineProjectedLifts.odd_T _ F s τ
  show projectU (q*q) (fun s => shintaniVec (q := q) b F s (TernaryThetaCosetTranslation.translate τ)) r = _
  rw [h]
  exact (congrFun (T_projectU (q*q) (fun s => shintaniVec (q := q) b F s τ)) r).symm

/-- The `S`-law of the projected lift. -/
lemma shintaniVecU_S (b : Bool) {F : ℍ → ℂ} (hcont : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F) (r : VecIndex q) (τ : ℍ) :
    shintaniVecU (q := q) b F r (TernaryThetaFourierInversion.inverted τ) =
      POS.Equiv.sFactor (q*q) b τ *
        TernaryThetaAffineSourceSpace.S (q*q) (fun s => shintaniVecU (q := q) b F s τ) r := by
  have h : (fun s => shintaniVec (q := q) b F s (TernaryThetaFourierInversion.inverted τ)) =
      POS.Equiv.sFactor (q*q) b τ •
        TernaryThetaAffineSourceSpace.S (q*q) (fun s => shintaniVec (q := q) b F s τ) := by
    funext s
    cases b
    · exact TernaryThetaAffineProjectedLifts.even_S _ F hcont hd s τ
    · exact TernaryThetaAffineProjectedLifts.odd_S _ F hcont hd s τ
  show projectU (q*q) (fun s => shintaniVec (q := q) b F s (TernaryThetaFourierInversion.inverted τ)) r = _
  rw [h, map_smul]
  have := congrFun (S_projectU (q*q) (fun s => shintaniVec (q := q) b F s τ)) r
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← this]
  rfl

open TernaryThetaAffineSourceUnitary in
/-- The divergence-theorem flux of the pairing of the projected theta lift with the kernel
(copy of `GreenFdo.flux_theta`). -/
theorem flux_thetaU (b : Bool) {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) (hcont : Continuous F) (z : ℍ) :
    FdoStokes.Flux (Ju (kB b) (kerPl (q := q) b z) (liftPlU (q := q) b F))
      (Jv (kB b) (kerPl (q := q) b z) (liftPlU (q := q) b F))
      (dJuLine (kB b) (kerPl (q := q) b z) (liftPlU (q := q) b F))
      (dJvLine (kB b) (kerPl (q := q) b z) (liftPlU (q := q) b F)) := by
  obtain ⟨s, hs1, hs2⟩ := multiplier_hasDerivAt (q := q) b
  have hd := hF.2.2.1
  refine flux_of_laws (kB b) (kerPl (q := q) b z) (liftPlU (q := q) b F) (kerPl_contDiffOn b z)
    (liftPlU_contDiffOn b hF)
    (matOf (TernaryThetaAffineSourceSpace.T (q * q))) (matOf (unitaryS (q * q)))
    (isUnitaryMat_matOf _ (T_normSq (q * q))) (isUnitaryMat_matOf _ (unitaryS_normSq (q * q))) s ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy r
    refine planar_T (q * q) (fun r τ => TernaryThetaAffineProjectedKernelDifferential.kernel b (q * q) r z τ) ?_ y hy r
    intro r τ
    cases b
    · exact TernaryThetaAffineProjectedKernels.even_T _ r z τ
    · exact TernaryThetaAffineProjectedKernels.odd_T _ r z τ
  · intro y hy r
    refine planar_T (q * q) (fun r τ => shintaniVecU (q := q) b F r τ) ?_ y hy r
    intro r τ
    exact shintaniVecU_T b F r τ
  · exact hs2
  · intro y hy r
    have := planar_S (q * q) (fun r τ => TernaryThetaAffineProjectedKernelDifferential.kernel b (q * q) r z τ)
      (POS.Equiv.sFactor (q * q) b) ?_ y hy r
    · rw [hs1 y hy]; simpa [kerPl, mul_assoc] using this
    · intro r τ
      cases b
      · exact TernaryThetaAffineProjectedKernels.even_S _ r z τ
      · exact TernaryThetaAffineProjectedKernels.odd_S _ r z τ
  · intro y hy r
    have := planar_S (q * q) (fun r τ => shintaniVecU (q := q) b F r τ)
      (POS.Equiv.sFactor (q * q) b) ?_ y hy r
    · rw [hs1 y hy]; simpa [liftPlU, mul_assoc] using this
    · intro r τ
      exact shintaniVecU_S b hcont hd r τ
  · intro y hy
    have h := POS.Equiv.weight_inverted_mul (q * q) b ⟨y, hy⟩
    rw [hs1 y hy]
    have e1 : (TernaryThetaFourierInversion.inverted ⟨y, hy⟩).im = (-y⁻¹).im := by
      show ((-y)⁻¹).im = _
      rw [neg_inv]
    have e2 := weight_eq_rpow b (TernaryThetaFourierInversion.inverted ⟨y, hy⟩)
    have e3 := weight_eq_rpow b ⟨y, hy⟩
    rw [e1] at e2
    have hn := normalizer_pos (q * q)
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
    have h' : (-y⁻¹).im ^ kB b * (‖POS.Equiv.sFactor (q * q) b ⟨y, hy⟩‖ ^ 2 * normalizer (q * q) ^ 2) =
        (UpperHalfPlane.mk y hy).im ^ kB b := by
      rw [← e3, ← e2, ← h]; ring
    simpa using h'

/-- Rapid decay of the projected planar lift and of its `Im`-derivative at the top cusp: a finite
linear combination of the `liftPl` components. -/
lemma liftPlU_decay (b : Bool) {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) (hreg : RegularRep q F)
    (r : VecIndex q) (n : ℕ) :
    ∃ C : ℝ, ∀ u t : ℝ, 1 ≤ t →
      t ^ n * ‖liftPlU b F r ⟨u, t⟩‖ ≤ C ∧ t ^ n * ‖D1 (liftPlU b F r) Complex.I ⟨u, t⟩‖ ≤ C := by
  set c : VecIndex q → ℂ := fun s => projectU (q*q) (Pi.single s 1) r with hc
  have e : liftPlU (q := q) b F r = fun y => ∑ s, c s * liftPl b F s y := by
    funext y
    exact shintaniVecU_eq_sum b F r _
  choose C hC using fun s => liftPl_decay b hF hreg s n
  refine ⟨∑ s, ‖c s‖ * C s, fun u t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hd : ∀ s, DifferentiableAt ℝ (liftPl b F s) ⟨u, t⟩ := fun s =>
    differentiableAt_of_cd (liftPl_contDiffOn b hF s) ht0
  have hD : D1 (liftPlU (q := q) b F r) Complex.I ⟨u, t⟩ =
      ∑ s, c s * D1 (liftPl b F s) Complex.I ⟨u, t⟩ := by
    rw [e]
    have := (HasFDerivAt.fun_sum (u := Finset.univ) (fun s _ => (hd s).hasFDerivAt.const_mul (c s))).fderiv
    unfold D1
    rw [this]
    simp [ContinuousLinearMap.sum_apply]
  have hz : 0 ≤ t ^ n := by positivity
  constructor
  · rw [show liftPlU (q := q) b F r ⟨u, t⟩ = ∑ s, c s * liftPl b F s ⟨u, t⟩ from congrFun e _]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hz).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC s u t ht).1 (norm_nonneg _)
  · rw [hD]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hz).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC s u t ht).2 (norm_nonneg _)

/-- **Cusp flux decay** (copy of `GreenFdo.flux_decay`): the top flux of the projected pairing vanishes.
`J_v(u,T) = T^k Σ_r (-∂_vΘ_r conj G_r + Θ_r conj ∂_vG_r)`, with `Θ_r, ∂_vΘ_r` polynomially bounded in `T`
and `G = projectU θ*F`, `∂_v G` rapidly decaying (finite linear combinations of `θ*F_s`, `∂_v θ*F_s`). -/
theorem flux_decayU (b : Bool) {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) (hreg : RegularRep q F) (z : ℍ) :
    Filter.Tendsto (fun T : ℝ => ∫ u in (-(1 / 2) : ℝ)..(1 / 2),
      Jv (kB b) (kerPl (q := q) b z) (liftPlU (q := q) b F) u T) Filter.atTop (nhds 0) := by
  refine tendsto_integral_Jv (kB b) (by cases b <;> norm_num [kB, TernaryThetaHalfSummandDifferential.weight])
    _ _ (kerPl_contDiffOn b z) (liftPlU_contDiffOn b hF) 2 (kerPl_growth b z) ?_
  intro r n
  exact liftPlU_decay b hF hreg r n

/-- The Green integrand for the projected lift. -/
def greenDiffU (b : Bool) (F : ℍ → ℂ) (z : ℍ) (τ : ℍ) : ℂ :=
  (RapidPeterssonPairing.weight b τ : ℂ) * ∑ r : VecIndex q,
    (star (shintaniVecU (q := q) b F r τ) *
      TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q * q) r z t) τ -
    TernaryThetaAffineProjectedKernelDifferential.kernel b (q * q) r z τ *
      star (TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (shintaniVecU (q := q) b F r) τ))

lemma greenDiffU_eq (b : Bool) {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) (hcont : Continuous F) (z : ℍ)
    (p : ℝ × ℝ) (hp : 0 < p.2) :
    greenDiffU (q := q) b F z (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩) / ((p.2 : ℂ) ^ 2) =
      dJuLine (kB b) (kerPl (q := q) b z) (liftPlU (q := q) b F) p.1 p.2 +
        dJvLine (kB b) (kerPl (q := q) b z) (liftPlU (q := q) b F) p.1 p.2 := by
  have hA := kerPl_contDiffOn (q := q) b z
  have hB := liftPlU_contDiffOn (q := q) b hF
  have hdiv := div_identity (kB b) (kerPl (q := q) b z) (liftPlU (q := q) b F) hA hB p.1 p.2 hp
  have hd := hasDerivAt_JuJv (kB b) (kerPl (q := q) b z) (liftPlU (q := q) b F) hA hB p.1 p.2 hp
  rw [hd.1.deriv, hd.2.deriv] at hdiv
  rw [hdiv]
  set τ : ℍ := ⟨⟨p.1, p.2⟩, hp⟩ with hτ
  have hτ' : UpperHalfPlane.ofComplex ⟨p.1, p.2⟩ = τ := UpperHalfPlane.ofComplex_apply_of_im_pos hp
  rw [hτ']
  have hre : τ.re = p.1 := rfl
  have him : τ.im = p.2 := rfl
  unfold greenDiffU
  rw [weight_eq_rpow, him]
  simp only [TernaryThetaKernelDifferential.weightedDelta, hre, him]
  rw [div_eq_mul_inv, mul_comm _ ((p.2 : ℂ) ^ 2)⁻¹, ← mul_assoc]
  congr 1
  · push_cast; ring
  · refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : kerPl (q := q) b z r ⟨p.1, p.2⟩ = TernaryThetaAffineProjectedKernelDifferential.kernel b (q * q) r z τ := by
      simp only [kerPl, planar]; rw [← hτ']
    have h2 : liftPlU (q := q) b F r ⟨p.1, p.2⟩ = shintaniVecU (q := q) b F r τ := by
      simp only [liftPlU, planar]; rw [← hτ']
    simp only [h1, h2, kerPl, liftPlU, planar, hτ', Complex.star_def]
    ring

/-- **Stokes step** for the projected lift. -/
theorem integral_greenDiffU (b : Bool) {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) (hcont : Continuous F) (hreg : RegularRep q F) (z : ℍ)
    (hint : MeasureTheory.IntegrableOn (greenDiffU (q := q) b F z) ModularGroup.fdo) :
    ∫ τ in ModularGroup.fdo, greenDiffU (q := q) b F z τ = 0 := by
  rw [integral_fdo_plane hint]
  have hint2 := integrableOn_fdo_plane hint
  have hint3 : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ =>
      dJuLine (kB b) (kerPl (q := q) b z) (liftPlU (q := q) b F) p.1 p.2 +
        dJvLine (kB b) (kerPl (q := q) b z) (liftPlU (q := q) b F) p.1 p.2) domP :=
    hint2.congr_fun (fun p hp => greenDiffU_eq b hF hcont z p hp.2.2) isOpen_domP.measurableSet
  have hst := FdoStokes.integral_fdo_div (flux_thetaU b hF hcont z) hint3 (flux_decayU b hF hreg z)
  rw [← hst]
  exact MeasureTheory.setIntegral_congr_fun isOpen_domP.measurableSet
    (fun p hp => greenDiffU_eq b hF hcont z p hp.2.2)

/-- **Green on `fdo` for the projected lift** (copy of `green_fdo_eq`). -/
theorem green_fdo_eqU (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F) (z : ℍ) :
    ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) * ∑ r, star (shintaniVecU (q := q) b F r τ) *
      TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ =
    ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) * ∑ r, TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ *
      star (TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (shintaniVecU (q := q) b F r) τ) := by
  have hR := regularRep_Delta hF
  obtain ⟨h1, h2, -⟩ := green_fdo_integrable_gen b (shintaniVecU_continuous b hF.2)
    (shintaniVecU_rapid b hF.2) (shintaniVecU_continuous b hR) (shintaniVecU_rapid b hR)
    (shintaniVecU_Delta b hF) z
  have hw : ∀ τ : ℍ, (wB b τ : ℂ) = (RapidPeterssonPairing.weight b τ : ℂ) := fun τ => by
    cases b <;> rfl
  have hd : ∀ τ : ℍ, greenDiffU (q := q) b F z τ =
      (wB b τ : ℂ) * ∑ r, star (shintaniVecU (q := q) b F r τ) *
        TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
          (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ -
      (wB b τ : ℂ) * ∑ r, TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ *
        star (TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
          (shintaniVecU (q := q) b F r) τ) := fun τ => by
    unfold greenDiffU
    rw [hw, ← mul_sub, Finset.sum_sub_distrib]
  have hint : IntegrableOn (greenDiffU (q := q) b F z) ModularGroup.fdo := by
    have := h1.sub h2
    exact this.congr_fun (fun τ _ => (hd τ).symm) ModularGroup.isOpen_fdo.measurableSet
  have h0 := integral_greenDiffU b hF.1 hF.1.continuous hF.2 z hint
  simp_rw [hd] at h0
  rw [integral_sub h1 h2, sub_eq_zero] at h0
  exact h0

end DirichletWeylBound.POS.Unit
