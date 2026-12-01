module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.GreenFlux
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.WeilInvariance
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.MultiplierSquare
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCoordinateMeasure
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaKernelDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfSummandDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedBoundaryJets

set_option maxSynthPendingDepth 3

/-!
# Green's identity on `fdo` for the weight `±1/2` theta pairing: the Weil laws as flux data

Planar extensions of the projected kernel and of the vector Shintani lift satisfy the hypotheses of
`GreenFlux.flux_of_laws` (unitary `T`/`S` matrices and a holomorphic multiplier).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.GreenFdo
open UpperHalfPlane GreenFlux

variable {q : ℕ} [NeZero q]

/-- The planar extension of a function on `ℍ` (by an arbitrary value below the real axis). -/
def planar (f : ℍ → ℂ) : ℂ → ℂ := fun y => f (UpperHalfPlane.ofComplex y)

lemma planar_coe (f : ℍ → ℂ) (τ : ℍ) : planar f (τ : ℂ) = f τ := by
  simp [planar, UpperHalfPlane.ofComplex_apply]

lemma planar_mk (f : ℍ → ℂ) {y : ℂ} (hy : 0 < y.im) : planar f y = f ⟨y, hy⟩ := by
  simp [planar, UpperHalfPlane.ofComplex_apply_of_im_pos hy]

/-- The matrix of a linear map of `R → ℂ`. -/
def matOf {R : Type*} [Fintype R] [DecidableEq R] (L : (R → ℂ) →ₗ[ℂ] (R → ℂ)) (r t : R) : ℂ :=
  L (fun j => if t = j then 1 else 0) r

lemma matOf_apply {R : Type*} [Fintype R] [DecidableEq R] (L : (R → ℂ) →ₗ[ℂ] (R → ℂ)) (f : R → ℂ) (r : R) :
    L f r = ∑ t, matOf L r t * f t := by
  conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ L f]
  simp [matOf, mul_comm]

lemma isUnitaryMat_matOf {R : Type*} [Fintype R] [DecidableEq R] (L : (R → ℂ) →ₗ[ℂ] (R → ℂ))
    (hL : ∀ U, TernaryThetaAffineSourceUnitary.normSq (L U) = TernaryThetaAffineSourceUnitary.normSq U) :
    IsUnitaryMat (matOf L) := by
  intro f g
  have := POS.Equiv.sum_mul_star_of_normSq L hL f g
  simpa [matOf_apply] using this

open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant TernaryThetaAffineSourceSpace in
/-- Planar `T`-law for any family obeying the Weil `T`-law on `ℍ`. -/
lemma planar_T (N : ℕ) [NeZero N] (A : Residues (width N) (period N) → ℍ → ℂ)
    (hA : ∀ r τ, A r (TernaryThetaCosetTranslation.translate τ) = T N (fun s => A s τ) r)
    (y : ℂ) (hy : 0 < y.im) (r : Residues (width N) (period N)) :
    planar (A r) (y + 1) = ∑ t, matOf (T N) r t * planar (A t) y := by
  have hy1 : 0 < (y + 1).im := by simpa using hy
  have e : UpperHalfPlane.ofComplex (y + 1) = TernaryThetaCosetTranslation.translate ⟨y, hy⟩ := by
    ext; simp [UpperHalfPlane.ofComplex_apply_of_im_pos hy1, TernaryThetaCosetTranslation.translate]
  calc planar (A r) (y + 1) = A r (TernaryThetaCosetTranslation.translate ⟨y, hy⟩) := by rw [planar, e]
    _ = T N (fun s => A s ⟨y, hy⟩) r := hA r _
    _ = ∑ t, matOf (T N) r t * A t ⟨y, hy⟩ := matOf_apply _ _ _
    _ = _ := by simp [planar_mk _ hy]

open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant TernaryThetaAffineSourceSpace
  TernaryThetaAffineSourceUnitary in
/-- Planar `S`-law for any family obeying the Weil `S`-law on `ℍ`. -/
lemma planar_S (N : ℕ) [NeZero N] (A : Residues (width N) (period N) → ℍ → ℂ) (m : ℍ → ℂ)
    (hA : ∀ r τ, A r (TernaryThetaFourierInversion.inverted τ) = m τ * S N (fun s => A s τ) r)
    (y : ℂ) (hy : 0 < y.im) (r : Residues (width N) (period N)) :
    planar (A r) (-y⁻¹) = m ⟨y, hy⟩ * normalizer N * ∑ t, matOf (unitaryS N) r t * planar (A t) y := by
  have hy1 : 0 < (-y⁻¹).im := im_neg_inv_pos hy
  have e : UpperHalfPlane.ofComplex (-y⁻¹) = TernaryThetaFourierInversion.inverted ⟨y, hy⟩ := by
    ext; simp [UpperHalfPlane.ofComplex_apply_of_im_pos hy1, TernaryThetaFourierInversion.inverted]
  have hS : ∀ U : Residues (width N) (period N) → ℂ, ∀ r, S N U r = (normalizer N : ℂ) * unitaryS N U r := by
    intro U r
    have := normalizer_pos N
    simp [unitaryS, this.ne']
  calc planar (A r) (-y⁻¹) = A r (TernaryThetaFourierInversion.inverted ⟨y, hy⟩) := by rw [planar, e]
    _ = m ⟨y, hy⟩ * ((normalizer N : ℂ) * unitaryS N (fun s => A s ⟨y, hy⟩) r) := by rw [hA r, hS]
    _ = _ := by
      rw [matOf_apply (unitaryS N)]
      simp only [planar_mk _ hy]
      ring

/-! ### The flux data of the projected theta kernel and of the Shintani lift -/

/-- The planar kernel family `y ↦ Θ_r(z, y)`. -/
def kerPl (b : Bool) (z : ℍ) : VecIndex q → ℂ → ℂ := fun r =>
  planar fun τ => TernaryThetaAffineProjectedKernelDifferential.kernel b (q * q) r z τ

/-- The planar lift family `y ↦ (θ*F)_r(y)`. -/
def liftPl (b : Bool) (F : ℍ → ℂ) : VecIndex q → ℂ → ℂ := fun r => planar (shintaniVec (q := q) b F r)

/-- The weight of `b` as a real number: `1/2` (even) or `-1/2` (odd). -/
abbrev kB (b : Bool) : ℝ := TernaryThetaHalfSummandDifferential.weight b

lemma weight_eq_rpow (b : Bool) (τ : ℍ) : RapidPeterssonPairing.weight b τ = τ.im ^ kB b := by
  cases b
  · simp [RapidPeterssonPairing.weight, kB, TernaryThetaHalfSummandDifferential.weight, Real.sqrt_eq_rpow]
  · simp only [RapidPeterssonPairing.weight, kB, TernaryThetaHalfSummandDifferential.weight, Real.sqrt_eq_rpow,
      if_true]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg τ.im_pos.le]

/-- **Leaf.**  The `S`-multiplier `sFactor · normalizer` of the parity-`b` theta kernel is the restriction
of a function holomorphic on the upper half plane with logarithmic derivative `k / y` (`k = ±1/2`):
`sFactor = c · y^{k}` for a constant `c`.  (`s² = κ y^{±1}` by `Fourier inversion`/`coefficient_inverted`, `s`
continuous, hence `s / y^{k}` is a continuous function with values in `{±√κ}`, constant on the connected `ℍ`.) -/
theorem multiplier_hasDerivAt (b : Bool) : ∃ s : ℂ → ℂ,
    (∀ (y : ℂ) (hy : 0 < y.im), s y = POS.Equiv.sFactor (q * q) b ⟨y, hy⟩ *
      TernaryThetaAffineSourceUnitary.normalizer (q * q)) ∧
    ∀ y : ℂ, 0 < y.im → HasDerivAt s ((kB b : ℂ) / y * s y) y := by
  obtain ⟨c, hc⟩ := POS.Equiv.exists_multiplier_cpow (q * q) b
  have hk : kB b = if b then -1 / 2 else 1 / 2 := rfl
  refine ⟨fun y => c * y ^ ((kB b : ℝ) : ℂ), fun y hy => ?_, fun y hy => ?_⟩
  · simpa [hk] using (hc ⟨y, hy⟩).symm
  · have hs : (y : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hy.ne')
    have hy0 : y ≠ 0 := Complex.slitPlane_ne_zero hs
    have h := ((hasDerivAt_id y).cpow_const (c := ((kB b : ℝ) : ℂ)) hs).const_mul c
    refine h.congr_deriv ?_
    simp only [id]
    rw [Complex.cpow_sub _ _ hy0, Complex.cpow_one]
    field_simp

/-- **Leaf.**  The planar projected kernel is `C²` in `τ`. -/
theorem kerPl_contDiffOn (b : Bool) (z : ℍ) (r : VecIndex q) : ContDiffOn ℝ 2 (kerPl b z r) upper := by
  open TernaryThetaAffineProjectedRegularity in
  have hJ : ContDiffOn ℝ 2 (kernelJet b (q * q) r z 0 0) PlaneJetSeries.upper := by
    have h : ContDiffOn ℝ 2 (fun p => (Fintype.card (TernaryThetaAffineSourceSpace.image (q * q)) : ℂ)⁻¹ *
        ∑ g : TernaryThetaAffineSourceSpace.image (q * q), PlaneJetSeries.sumJet
          (TernaryThetaRectangularTauJets.jet b (TernaryThetaAffineCoordinates.width (q * q))
            (TernaryThetaAffineCoordinates.period (q * q)) (g.val r) (TernaryThetaSelectedDilation.halfSource z)) 0 0 p)
        PlaneJetSeries.upper :=
      contDiffOn_const.mul (ContDiffOn.sum fun g _ =>
        (TernaryThetaRectangularTauJets.contDiffOn_sumJet b _ _ _ _ 0 0).of_le (by simp))
    exact h
  have hs : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => (Real.sqrt p.2 : ℂ)) PlaneJetSeries.upper := by
    intro p hp
    have : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Real.sqrt p.2) p :=
      (Real.contDiffAt_sqrt (ne_of_gt hp)).comp p contDiffAt_snd
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p this).contDiffWithinAt
  have hG : ContDiffOn ℝ 2 (fun p : ℝ × ℝ =>
      TernaryThetaHalfTauDifferential.normalizedJet b (kernelJet b (q * q) r z) p.1 p.2)
      PlaneJetSeries.upper := by
    cases b
    · exact hs.mul hJ
    · have h3 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => (p.2 : ℂ) * (Real.sqrt p.2 : ℂ)) PlaneJetSeries.upper :=
        (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffOn.mul hs
      exact h3.mul hJ
  have := hG.comp Complex.equivRealProdCLM.contDiff.contDiffOn (s := upper) (fun y hy => hy)
  refine this.congr fun y hy => ?_
  have hy' : 0 < y.im := hy
  simp only [kerPl, planar_mk _ hy', Function.comp]
  rw [TernaryThetaAffineProjectedKernelDifferential.kernel_eq_normalizedJet]
  rfl

open EisensteinSpatialKernel in
open scoped ContDiff in
/-- A jet family `J j k` whose members are Fréchet differentiable on the upper half plane with
gradient `(J (j+1) k, J j (k+1))` is smooth there. -/
lemma contDiffOn_jet_of_hasFDerivAt (J : ℕ → ℕ → Plane → ℂ)
    (hJ : ∀ j k p, 0 < p.2 → HasFDerivAt (J j k) (gradient (J (j+1) k p) (J j (k+1) p)) p)
    (h k : ℕ) : ContDiffOn ℝ ∞ (J h k) PlaneJetSeries.upper := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing h k with
  | zero =>
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact fun p hp => (hJ h k p hp).continuousAt.continuousWithinAt
  | succ m ih =>
    have hs : IsOpen PlaneJetSeries.upper := isOpen_lt continuous_const continuous_snd
    rw [show ((m+1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞)+1 by simp]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs.uniqueDiffOn).mpr
    refine ⟨by simp, fun p => gradient (J (h+1) k p) (J h (k+1) p), ?_,
      fun p hp => (hJ h k p hp).hasFDerivWithinAt⟩
    exact (contDiffOn_const.smulRight (ih (h+1) k)).add
      (contDiffOn_const.smulRight (ih h (k+1)))

/-- **Leaf.**  The planar vector Shintani lift of a test function is `C²`. -/
theorem liftPl_contDiffOn (b : Bool) {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) (r : VecIndex q) :
    ContDiffOn ℝ 2 (liftPl b F r) upper := by
  open TernaryThetaAffineProjectedRegularity in
  have hcont : Continuous F := by
    have : F = CompactQuotientGreen.coord F ∘ (fun z : ℍ => (z : ℂ)) := by
      funext z; simp [CompactQuotientGreen.coord, UpperHalfPlane.ofComplex_apply]
    rw [this]
    exact hF.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe (fun z => z.im_pos)
  have hd := hF.2.2.1
  open TernaryThetaAffineProjectedRegularity in
  have hJ : ContDiffOn ℝ 2 (liftJet b (q * q) F r 0 0) PlaneJetSeries.upper :=
    ((contDiffOn_jet_of_hasFDerivAt _ (liftJet_derivatives b (q * q) F hcont hd r) 0 0).of_le (by simp))
  have hs : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => (Real.sqrt p.2 : ℂ)) PlaneJetSeries.upper := by
    intro p hp
    have : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Real.sqrt p.2) p :=
      (Real.contDiffAt_sqrt (ne_of_gt hp)).comp p contDiffAt_snd
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p this).contDiffWithinAt
  have hG : ContDiffOn ℝ 2 (fun p : ℝ × ℝ =>
      TernaryThetaHalfTauDifferential.normalizedJet b (TernaryThetaAffineProjectedRegularity.liftJet b (q * q) F r) p.1 p.2)
      PlaneJetSeries.upper := by
    cases b
    · exact hs.mul hJ
    · have h3 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => (p.2 : ℂ) * (Real.sqrt p.2 : ℂ)) PlaneJetSeries.upper :=
        (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffOn.mul hs
      exact h3.mul hJ
  have := hG.comp Complex.equivRealProdCLM.contDiff.contDiffOn (s := upper) (fun y hy => hy)
  refine this.congr fun y hy => ?_
  have hy' : 0 < y.im := hy
  simp only [liftPl, planar_mk _ hy', Function.comp]
  cases b
  · simp only [shintaniVec]
    rw [TernaryThetaAffineProjectedRegularity.even_lift_eq _ F hcont hd]
    rfl
  · simp only [shintaniVec]
    rw [TernaryThetaAffineProjectedRegularity.odd_lift_eq _ F hcont hd]
    rfl

open TernaryThetaAffineSourceUnitary in
/-- **The divergence-theorem flux of the theta pairing.**  For a test function `F`, the flux of
`(Θ_r(z, ·), (θ*F)_r)` satisfies all hypotheses of `FdoStokes.Flux`. -/
theorem flux_theta (b : Bool) {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) (hcont : Continuous F) (z : ℍ) :
    FdoStokes.Flux (Ju (kB b) (kerPl (q := q) b z) (liftPl (q := q) b F)) (Jv (kB b) (kerPl (q := q) b z) (liftPl (q := q) b F))
      (dJuLine (kB b) (kerPl (q := q) b z) (liftPl (q := q) b F)) (dJvLine (kB b) (kerPl (q := q) b z) (liftPl (q := q) b F)) := by
  obtain ⟨s, hs1, hs2⟩ := multiplier_hasDerivAt (q := q) b
  have hd := hF.2.2.1
  refine flux_of_laws (kB b) (kerPl (q := q) b z) (liftPl (q := q) b F) (kerPl_contDiffOn b z) (liftPl_contDiffOn b hF)
    (matOf (TernaryThetaAffineSourceSpace.T (q * q))) (matOf (unitaryS (q * q)))
    (isUnitaryMat_matOf _ (T_normSq (q * q))) (isUnitaryMat_matOf _ (unitaryS_normSq (q * q))) s ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy r
    refine planar_T (q * q) (fun r τ => TernaryThetaAffineProjectedKernelDifferential.kernel b (q * q) r z τ) ?_ y hy r
    intro r τ
    cases b
    · exact TernaryThetaAffineProjectedKernels.even_T _ r z τ
    · exact TernaryThetaAffineProjectedKernels.odd_T _ r z τ
  · intro y hy r
    refine planar_T (q * q) (fun r τ => shintaniVec (q := q) b F r τ) ?_ y hy r
    intro r τ
    cases b
    · exact TernaryThetaAffineProjectedLifts.even_T _ F r τ
    · exact TernaryThetaAffineProjectedLifts.odd_T _ F r τ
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
    have := planar_S (q * q) (fun r τ => shintaniVec (q := q) b F r τ)
      (POS.Equiv.sFactor (q * q) b) ?_ y hy r
    · rw [hs1 y hy]; simpa [liftPl, mul_assoc] using this
    · intro r τ
      cases b
      · exact TernaryThetaAffineProjectedLifts.even_S _ F hcont hd r τ
      · exact TernaryThetaAffineProjectedLifts.odd_S _ F hcont hd r τ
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

/-! ### Decay of the top flux -/

section FluxDecay

/-- Abstract top-flux decay: polynomial growth of `A` and `D₂ A`, rapid decay of `B` and `D₂ B`
(uniformly in the real part) force `∫_{-1/2}^{1/2} J_v(u,T) du → 0`. -/
theorem tendsto_integral_Jv {R : Type*} [Fintype R] (k : ℝ) (hk : k ≤ 1) (A B : R → ℂ → ℂ)
    (hA : ∀ r, ContDiffOn ℝ 2 (A r) upper) (hB : ∀ r, ContDiffOn ℝ 2 (B r) upper) (m : ℕ)
    (hAb : ∀ r, ∃ C : ℝ, ∀ u t : ℝ, 1 ≤ t →
      ‖A r ⟨u, t⟩‖ ≤ C * t ^ m ∧ ‖D1 (A r) I ⟨u, t⟩‖ ≤ C * t ^ m)
    (hBb : ∀ r, ∀ n : ℕ, ∃ C : ℝ, ∀ u t : ℝ, 1 ≤ t →
      t ^ n * ‖B r ⟨u, t⟩‖ ≤ C ∧ t ^ n * ‖D1 (B r) I ⟨u, t⟩‖ ≤ C) :
    Filter.Tendsto (fun T : ℝ => ∫ u in (-(1 / 2) : ℝ)..(1 / 2), Jv k A B u T) Filter.atTop (nhds 0) := by
  choose CA hCA using hAb
  choose CB hCB using fun r => hBb r (m + 2)
  have hCA0 : ∀ r, 0 ≤ CA r := fun r => by
    have := (hCA r 0 1 le_rfl).1
    simp at this
    linarith [norm_nonneg (A r ⟨0, 1⟩)]
  have hCB0 : ∀ r, 0 ≤ CB r := fun r => by
    have := (hCB r 0 1 le_rfl).1
    simp at this
    linarith [norm_nonneg (B r ⟨0, 1⟩)]
  set K : ℝ := ∑ r, 2 * (CA r * CB r) with hK
  have hbound : ∀ u t : ℝ, 1 ≤ t → ‖Jv k A B u t‖ ≤ K / t := by
    intro u t ht
    have ht0 : 0 < t := by linarith
    rw [Jv_eq' k A B hA hB u t ht0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ht0 k)]
    have hrp : t ^ k ≤ t := by
      calc t ^ k ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht hk
        _ = t := Real.rpow_one t
    have hsum : ‖∑ r, (-D1 (A r) I ⟨u, t⟩ * starRingEnd ℂ (B r ⟨u, t⟩) +
        A r ⟨u, t⟩ * starRingEnd ℂ (D1 (B r) I ⟨u, t⟩))‖ ≤ K / t ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      rw [hK, Finset.sum_div]
      refine Finset.sum_le_sum fun r _ => ?_
      obtain ⟨a1, a2⟩ := hCA r u t ht
      obtain ⟨b1, b2⟩ := hCB r u t ht
      have htm : 0 < t ^ (m + 2) := pow_pos ht0 _
      have e : t ^ (m + 2) = t ^ m * t ^ 2 := pow_add _ _ _
      have hb1 : ‖B r ⟨u, t⟩‖ ≤ CB r / t ^ (m + 2) := by rw [le_div_iff₀ htm]; linarith
      have hb2 : ‖D1 (B r) I ⟨u, t⟩‖ ≤ CB r / t ^ (m + 2) := by rw [le_div_iff₀ htm]; linarith
      have key : CA r * t ^ m * (CB r / t ^ (m + 2)) = CA r * CB r / t ^ 2 := by
        rw [e]; field_simp
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_conj, Complex.norm_conj]
      have h1 : ‖D1 (A r) I ⟨u, t⟩‖ * ‖B r ⟨u, t⟩‖ ≤ CA r * t ^ m * (CB r / t ^ (m + 2)) :=
        mul_le_mul a2 hb1 (norm_nonneg _) (by have := hCA0 r; positivity)
      have h2 : ‖A r ⟨u, t⟩‖ * ‖D1 (B r) I ⟨u, t⟩‖ ≤ CA r * t ^ m * (CB r / t ^ (m + 2)) :=
        mul_le_mul a1 hb2 (norm_nonneg _) (by have := hCA0 r; positivity)
      rw [key] at h1 h2
      calc _ ≤ CA r * CB r / t ^ 2 + CA r * CB r / t ^ 2 := add_le_add h1 h2
        _ = _ := by ring
    calc t ^ k * ‖_‖ ≤ t * (K / t ^ 2) :=
          mul_le_mul hrp hsum (norm_nonneg _) ht0.le
      _ = K / t := by field_simp
  have hev : ∀ᶠ T : ℝ in Filter.atTop, ‖∫ u in (-(1 / 2) : ℝ)..(1 / 2), Jv k A B u T‖ ≤ K / T := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(1 / 2 : ℝ)) (b := 1 / 2)
      (f := fun u => Jv k A B u T) (C := K / T) (fun u _ => hbound u T hT)
    have h2 : |(2 : ℝ)⁻¹ + 2⁻¹| = 1 := by norm_num
    simpa [h2] using this
  refine squeeze_zero_norm' hev ?_
  have := tendsto_inv_atTop_zero.const_mul K
  simp only [mul_zero] at this
  exact this.congr fun x => (div_eq_mul_inv K x).symm

open TernaryThetaAffineProjectedRegularity TernaryThetaHalfTauDifferential in
/-- The raw `τ`-jet series of the kernel is bounded for `Im τ ≥ 1`, uniformly in `Re τ`. -/
lemma sumJet_bounded (b : Bool) (M R : ℕ) [NeZero M] [NeZero R] (r : TernaryThetaRectangularDiscriminant.Residues M R) (z : ℍ) (j k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × ℝ, 1 ≤ p.2 →
      ‖PlaneJetSeries.sumJet (TernaryThetaRectangularTauJets.jet b M R r z) j k p‖ ≤ B := by
  obtain ⟨D, hD, τ, -, h⟩ := TernaryThetaRectangularTauJets.pointwise_bound b M R r one_pos j k
  refine ⟨D * ∑' w, ‖TernaryThetaRectangularEvenKernel.term M R r z τ w‖, ?_, fun p hp => ?_⟩
  · exact mul_nonneg hD (tsum_nonneg fun _ => norm_nonneg _)
  · have hs := PlaneJetSeries.summable_norm (TernaryThetaRectangularTauJets.bandBounds b M R r z) j k
      (p := p) (lt_of_lt_of_le one_pos hp)
    calc _ ≤ ∑' w, ‖TernaryThetaRectangularTauJets.jet b M R r z w j k p‖ :=
          norm_tsum_le_tsum_norm hs
      _ ≤ ∑' w, D * ‖TernaryThetaRectangularEvenKernel.term M R r z τ w‖ :=
          hs.tsum_le_tsum (fun w => h z p hp w)
            ((TernaryThetaRectangularEvenKernel.summable M R r z τ).norm.mul_left D)
      _ = _ := tsum_mul_left

open TernaryThetaAffineProjectedRegularity TernaryThetaSelectedDilation in
/-- The projected kernel jets are bounded for `Im τ ≥ 1`, uniformly in `Re τ`. -/
lemma kernelJet_bounded (b : Bool) (z : ℍ) (r : VecIndex q) (j k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × ℝ, 1 ≤ p.2 → ‖kernelJet b (q * q) r z j k p‖ ≤ B := by
  choose B hB0 hB using fun s : VecIndex q => sumJet_bounded b (TernaryThetaAffineCoordinates.width (q * q))
    (TernaryThetaAffineCoordinates.period (q * q)) s (halfSource z) j k
  refine ⟨∑ t, ‖matOf (TernaryThetaAffineSourceSpace.project (q * q)) r t‖ * B t,
    Finset.sum_nonneg fun t _ => mul_nonneg (norm_nonneg _) (hB0 t), fun p hp => ?_⟩
  unfold kernelJet
  rw [matOf_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB t p hp) (norm_nonneg _)

open TernaryThetaHalfTauDifferential in
/-- `y`-derivative of a normalized jet. -/
lemma deriv_normalizedJet_y (b : Bool) (J : ℕ → ℕ → ℝ × ℝ → ℂ)
    (hJ : ∀ j k p, 0 < p.2 → HasFDerivAt (J j k) (EisensteinSpatialKernel.gradient (J (j+1) k p) (J j (k+1) p)) p)
    (u v : ℝ) (hv : 0 < v) :
    deriv (fun t => normalizedJet b J u t) v =
      TernaryThetaAffineProjectedBoundaryJets.firstFactor b v * J 0 0 (u, v) +
        normalFactor b v * J 0 1 (u, v) := by
  cases b
  · exact TernaryThetaCosetTauDifferential.normalized_y J hJ u v hv
  · exact TernaryThetaRamifiedOddTauDifferential.normalized_y J hJ u v hv

open TernaryThetaHalfTauDifferential in
lemma norm_normalFactor_le (b : Bool) {t : ℝ} (ht : 1 ≤ t) : ‖normalFactor b t‖ ≤ t ^ 2 := by
  have hs : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hs0 := Real.sqrt_nonneg t
  cases b
  · simp only [normalFactor, Bool.false_eq_true, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs0]
    nlinarith
  · simp only [normalFactor, ↓reduceIte, OddSqrtProductDifferential.value, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hs0, abs_of_nonneg (by linarith : (0:ℝ) ≤ t)]
    nlinarith

lemma norm_firstFactor_le (b : Bool) {t : ℝ} (ht : 1 ≤ t) :
    ‖TernaryThetaAffineProjectedBoundaryJets.firstFactor b t‖ ≤ 2 * t ^ 2 := by
  have hs : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hs0 := Real.sqrt_nonneg t
  have ht0 : 0 < t := by linarith
  cases b
  · simp only [TernaryThetaAffineProjectedBoundaryJets.firstFactor, Bool.false_eq_true, ↓reduceIte,
      SqrtProductDifferential.first, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0,
      norm_mul, abs_of_pos ht0]
    norm_num
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · simp only [TernaryThetaAffineProjectedBoundaryJets.firstFactor, ↓reduceIte,
      OddSqrtProductDifferential.first, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs0]
    norm_num
    rw [div_le_iff₀ (by norm_num)]
    nlinarith

open TernaryThetaAffineProjectedRegularity in
lemma kerPl_eq_normalizedJet (b : Bool) (z : ℍ) (r : VecIndex q) {y : ℂ} (hy : 0 < y.im) :
    kerPl b z r y = TernaryThetaHalfTauDifferential.normalizedJet b (kernelJet b (q * q) r z) y.re y.im := by
  simp only [kerPl, planar_mk _ hy]
  rw [TernaryThetaAffineProjectedKernelDifferential.kernel_eq_normalizedJet]
  rfl

open TernaryThetaAffineProjectedRegularity in
/-- Polynomial growth of the planar kernel and of its `Im`-derivative at the top cusp. -/
lemma kerPl_growth (b : Bool) (z : ℍ) (r : VecIndex q) :
    ∃ C : ℝ, ∀ u t : ℝ, 1 ≤ t →
      ‖kerPl b z r ⟨u, t⟩‖ ≤ C * t ^ 2 ∧ ‖D1 (kerPl b z r) Complex.I ⟨u, t⟩‖ ≤ C * t ^ 2 := by
  obtain ⟨B0, hB0, h0⟩ := kernelJet_bounded b z r 0 0
  obtain ⟨B1, hB1, h1⟩ := kernelJet_bounded b z r 0 1
  refine ⟨2 * (B0 + B1), fun u t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hy : 0 < (⟨u, t⟩ : ℂ).im := ht0
  have e1 : kerPl b z r ⟨u, t⟩ = TernaryThetaHalfTauDifferential.normalizedJet b (kernelJet b (q * q) r z) u t :=
    kerPl_eq_normalizedJet b z r hy
  have n0 := h0 (u, t) ht
  have n1 := h1 (u, t) ht
  have nf := norm_normalFactor_le b ht
  have ff := norm_firstFactor_le b ht
  have t2 : 0 ≤ t ^ 2 := by positivity
  constructor
  · rw [e1]
    unfold TernaryThetaHalfTauDifferential.normalizedJet
    rw [norm_mul]
    nlinarith [norm_nonneg (kernelJet b (q * q) r z 0 0 (u, t)), norm_nonneg (TernaryThetaHalfTauDifferential.normalFactor b t)]
  · rw [← deriv_line_v (kerPl_contDiffOn b z r) u t ht0]
    have ev : (fun s : ℝ => kerPl b z r ⟨u, s⟩) =ᶠ[nhds t]
        fun s => TernaryThetaHalfTauDifferential.normalizedJet b (kernelJet b (q * q) r z) u s := by
      filter_upwards [Ioi_mem_nhds ht0] with s hs
      exact kerPl_eq_normalizedJet b z r (y := ⟨u, s⟩) hs
    rw [ev.deriv_eq, deriv_normalizedJet_y b _ (kernelJet_derivatives b (q * q) r z) u t ht0]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [norm_nonneg (kernelJet b (q * q) r z 0 0 (u, t)), norm_nonneg (kernelJet b (q * q) r z 0 1 (u, t)),
      norm_nonneg (TernaryThetaHalfTauDifferential.normalFactor b t),
      norm_nonneg (TernaryThetaAffineProjectedBoundaryJets.firstFactor b t),
      mul_le_mul ff n0 (norm_nonneg _) (by positivity), mul_le_mul nf n1 (norm_nonneg _) t2]

open TernaryThetaAffineProjectedRegularity in
lemma liftPl_eq_normalizedJet (b : Bool) {F : ℍ → ℂ} (hreg : RegularRep q F) (r : VecIndex q) {y : ℂ}
    (hy : 0 < y.im) :
    liftPl b F r y = TernaryThetaHalfTauDifferential.normalizedJet b (liftJet b (q * q) F r) y.re y.im := by
  simp only [liftPl, planar_mk _ hy]
  cases b
  · simp only [shintaniVec]
    rw [TernaryThetaAffineProjectedRegularity.even_lift_eq _ F hreg.continuous hreg.decay]
    rfl
  · simp only [shintaniVec]
    rw [TernaryThetaAffineProjectedRegularity.odd_lift_eq _ F hreg.continuous hreg.decay]
    rfl

/-- Rapid decay of the planar lift and of its `Im`-derivative at the top cusp. -/
lemma liftPl_decay (b : Bool) {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) (hreg : RegularRep q F) (r : VecIndex q) (n : ℕ) :
    ∃ C : ℝ, ∀ u t : ℝ, 1 ≤ t →
      t ^ n * ‖liftPl b F r ⟨u, t⟩‖ ≤ C ∧ t ^ n * ‖D1 (liftPl b F r) Complex.I ⟨u, t⟩‖ ≤ C := by
  have hr1 : HalfPlaneRapidDecay.Rapid (shintaniVec (q := q) b F r) := by
    cases b
    · exact TernaryThetaAffineProjectedDecay.even_rapid (q*q) F hreg.continuous hreg.decay hreg.integrable hreg.mean r
    · exact TernaryThetaAffineProjectedDecay.odd_rapid (q*q) F hreg.continuous hreg.decay hreg.integrable hreg.mean r
  have hr2 := TernaryThetaAffineProjectedBoundaryJets.rapid_y b (q*q) F hreg.continuous hreg.decay r
    hreg.integrable hreg.mean
  obtain ⟨C1, -, h1⟩ := hr1 n
  obtain ⟨C2, -, h2⟩ := hr2 n
  refine ⟨max C1 C2, fun u t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hy : 0 < (⟨u, t⟩ : ℂ).im := ht0
  let τ : ℍ := ⟨⟨u, t⟩, hy⟩
  have hτ : (1 / 2 : ℝ) ≤ τ.im := by show (1 / 2 : ℝ) ≤ t; linarith
  constructor
  · have : liftPl b F r ⟨u, t⟩ = shintaniVec (q := q) b F r τ := planar_mk _ hy
    rw [this]
    exact (h1 τ hτ).trans (le_max_left _ _)
  · have hD := deriv_line_v (liftPl_contDiffOn b hF r) u t ht0
    have ev : (fun s : ℝ => liftPl b F r ⟨u, s⟩) =ᶠ[nhds t]
        fun s => TernaryThetaHalfTauDifferential.normalizedJet b
          (TernaryThetaAffineProjectedRegularity.liftJet b (q * q) F r) u s := by
      filter_upwards [Ioi_mem_nhds ht0] with s hs
      exact liftPl_eq_normalizedJet b hreg r (y := ⟨u, s⟩) hs
    have : D1 (liftPl b F r) Complex.I ⟨u, t⟩ =
        TernaryThetaAffineProjectedBoundaryJets.y b (q * q) F r τ := by
      rw [← hD, ev.deriv_eq]; rfl
    rw [this]
    exact (h2 τ hτ).trans (le_max_right _ _)

end FluxDecay

/-- **Leaf.**  The top flux vanishes: `∫_{-1/2}^{1/2} J_v(u, T) du → 0` as `T → ∞`.  (`J_v(u,T) =
T^k Σ_r (-∂_v Θ_r conj G_r + Θ_r conj ∂_v G_r)`; `Θ_r, ∂_vΘ_r` grow polynomially in `T`
(`TernaryThetaCuspJets`/`TernaryThetaCuspLaplacian` τ-jets), `G_r, ∂_v G_r` decay rapidly
(`ActualThetaAffineProjectedBoundary`, `shintaniVec_rapid`), uniformly in `u`.) -/
theorem flux_decay (b : Bool) {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) (hreg : RegularRep q F) (z : ℍ) :
    Filter.Tendsto (fun T : ℝ => ∫ u in (-(1 / 2) : ℝ)..(1 / 2),
      Jv (kB b) (kerPl (q := q) b z) (liftPl (q := q) b F) u T) Filter.atTop (nhds 0) := by
  refine tendsto_integral_Jv (kB b) (by cases b <;> norm_num [kB, TernaryThetaHalfSummandDifferential.weight])
    _ _ (kerPl_contDiffOn b z) (liftPl_contDiffOn b hF) 2 (kerPl_growth b z) ?_
  intro r n
  exact liftPl_decay b hF hreg r n

/-- The standard fundamental domain in `(u, v)` coordinates. -/
def domP : Set (ℝ × ℝ) := {p | |p.1| < 1 / 2 ∧ 1 < p.1 ^ 2 + p.2 ^ 2 ∧ 0 < p.2}

/-- The chart `(u, v) ↦ ofComplex (u + i v)` from the plane to `ℍ`. -/
def chart (p : ℝ × ℝ) : ℍ := UpperHalfPlane.ofComplex ⟨p.1, p.2⟩

lemma measurable_chart : Measurable chart :=
  CuspCoordinateMeasure.measurable_ofComplex.comp
    (Complex.measurableEquivRealProd.symm.measurable)

lemma isOpen_domP : IsOpen domP := by
  have : domP = {p : ℝ × ℝ | |p.1| < 1 / 2} ∩ ({p : ℝ × ℝ | 1 < p.1 ^ 2 + p.2 ^ 2} ∩ {p : ℝ × ℝ | 0 < p.2}) := by
    ext p; simp [domP]
  rw [this]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop)))

lemma measurableSet_domP : MeasurableSet domP := isOpen_domP.measurableSet

lemma image_fdo : UpperHalfPlane.coe '' ModularGroup.fdo = Complex.measurableEquivRealProd.symm '' domP := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z.re, z.im), ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hz
      refine ⟨h2, ?_, z.im_pos⟩
      have := Complex.normSq_apply (z : ℂ)
      simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at *
      nlinarith
    · apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨⟨⟨p.1, p.2⟩, h3⟩, ⟨?_, h1⟩, rfl⟩
    · rw [Complex.normSq_apply]
      show 1 < p.1 * p.1 + p.2 * p.2
      nlinarith

/-- Lebesgue-measure form of the hyperbolic area on `fdo`. -/
lemma lintegral_fdo (f : ℍ → ENNReal) (hf : Measurable f) :
    ∫⁻ z in ModularGroup.fdo, f z =
      ∫⁻ p in domP, ENNReal.ofReal (1 / p.2 ^ 2) * f (chart p) := by
  have hfdo : MeasurableSet ModularGroup.fdo := ModularGroup.isOpen_fdo.measurableSet
  rw [CuspCoordinateMeasure.hyperbolic_lintegral f hf _ hfdo, image_fdo]
  have he := Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding
    (fun w : ℂ => ENNReal.ofReal (1/w.im^2) * f (UpperHalfPlane.ofComplex w)) domP
  rw [← he]
  rfl

/-- The density measure on the plane whose pushforward by `chart` is the hyperbolic measure on `fdo`. -/
def μP : MeasureTheory.Measure (ℝ × ℝ) :=
  (MeasureTheory.volume.restrict domP).withDensity (fun p => ENNReal.ofReal (1 / p.2 ^ 2))

lemma measurable_dens : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.2 ^ 2)) :=
  (measurable_const.div (measurable_snd.pow_const 2)).ennreal_ofReal

lemma map_chart : MeasureTheory.Measure.map chart μP = MeasureTheory.volume.restrict ModularGroup.fdo := by
  ext s hs
  rw [MeasureTheory.Measure.map_apply measurable_chart hs, μP,
    MeasureTheory.withDensity_apply _ (measurable_chart hs)]
  have h := lintegral_fdo (s.indicator 1) (measurable_one.indicator hs)
  rw [MeasureTheory.lintegral_indicator_one hs] at h
  rw [MeasureTheory.Measure.restrict_apply hs] at h
  rw [MeasureTheory.Measure.restrict_apply hs, h, ← MeasureTheory.lintegral_indicator (measurable_chart hs)]
  refine MeasureTheory.lintegral_congr fun p => ?_
  by_cases hp : chart p ∈ s <;> simp [hp, Set.indicator]

lemma integrable_μP {φ : ℍ → ℂ} (hφ : MeasureTheory.IntegrableOn φ ModularGroup.fdo) :
    MeasureTheory.Integrable (fun p => φ (chart p)) μP := by
  have h : MeasureTheory.Integrable φ (MeasureTheory.Measure.map chart μP) := by
    rw [map_chart]; exact hφ
  exact (MeasureTheory.integrable_map_measure (by rw [map_chart]; exact hφ.aestronglyMeasurable)
    measurable_chart.aemeasurable).mp h

/-- **Leaf.**  Hyperbolic measure on `fdo` in `(u, v)` coordinates: integrability. -/
theorem integrableOn_fdo_plane {φ : ℍ → ℂ} (hφ : MeasureTheory.IntegrableOn φ ModularGroup.fdo) :
    MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ => φ (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩) / ((p.2 : ℂ) ^ 2)) domP := by
  have h := (MeasureTheory.integrable_withDensity_iff_integrable_smul' measurable_dens
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp (integrable_μP hφ)
  refine h.congr ((MeasureTheory.ae_restrict_iff' measurableSet_domP).mpr
    (Filter.Eventually.of_forall fun p hp => ?_))
  have : 0 < p.2 := hp.2.2
  simp only [chart, Complex.real_smul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  push_cast; field_simp

/-- **Leaf.**  Hyperbolic measure on `fdo` in `(u, v)` coordinates: `dμ = du dv / v²`. -/
theorem integral_fdo_plane {φ : ℍ → ℂ} (hφ : MeasureTheory.IntegrableOn φ ModularGroup.fdo) :
    ∫ τ in ModularGroup.fdo, φ τ =
      ∫ p in domP, φ (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩) / ((p.2 : ℂ) ^ 2) := by
  rw [← map_chart, MeasureTheory.integral_map measurable_chart.aemeasurable
    (by rw [map_chart]; exact hφ.aestronglyMeasurable), μP,
    integral_withDensity_eq_integral_toReal_smul measurable_dens
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_domP fun p hp => ?_
  have : 0 < p.2 := hp.2.2
  simp only [chart, Complex.real_smul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  push_cast; field_simp

/-- The Green integrand `w Σ_r (conj G_r · Δ_k Θ_r - Θ_r · conj Δ_k G_r)`. -/
def greenDiff (b : Bool) (F : ℍ → ℂ) (z : ℍ) (τ : ℍ) : ℂ :=
  (RapidPeterssonPairing.weight b τ : ℂ) * ∑ r : VecIndex q,
    (star (shintaniVec (q := q) b F r τ) *
      TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q * q) r z t) τ -
    TernaryThetaAffineProjectedKernelDifferential.kernel b (q * q) r z τ *
      star (TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (shintaniVec (q := q) b F r) τ))

lemma greenDiff_eq (b : Bool) {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) (hcont : Continuous F) (z : ℍ)
    (p : ℝ × ℝ) (hp : 0 < p.2) :
    greenDiff (q := q) b F z (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩) / ((p.2 : ℂ) ^ 2) =
      dJuLine (kB b) (kerPl (q := q) b z) (liftPl (q := q) b F) p.1 p.2 +
        dJvLine (kB b) (kerPl (q := q) b z) (liftPl (q := q) b F) p.1 p.2 := by
  have hflux := flux_theta (q := q) b hF hcont z
  have hA := kerPl_contDiffOn (q := q) b z
  have hB := liftPl_contDiffOn (q := q) b hF
  have hdiv := div_identity (kB b) (kerPl (q := q) b z) (liftPl (q := q) b F) hA hB p.1 p.2 hp
  have hd := hasDerivAt_JuJv (kB b) (kerPl (q := q) b z) (liftPl (q := q) b F) hA hB p.1 p.2 hp
  rw [hd.1.deriv, hd.2.deriv] at hdiv
  rw [hdiv]
  set τ : ℍ := ⟨⟨p.1, p.2⟩, hp⟩ with hτ
  have hτ' : UpperHalfPlane.ofComplex ⟨p.1, p.2⟩ = τ := UpperHalfPlane.ofComplex_apply_of_im_pos hp
  rw [hτ']
  have hre : τ.re = p.1 := rfl
  have him : τ.im = p.2 := rfl
  unfold greenDiff
  rw [weight_eq_rpow, him]
  simp only [TernaryThetaKernelDifferential.weightedDelta, hre, him]
  rw [div_eq_mul_inv, mul_comm _ ((p.2 : ℂ) ^ 2)⁻¹, ← mul_assoc]
  congr 1
  · push_cast; ring
  · refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : kerPl (q := q) b z r ⟨p.1, p.2⟩ = TernaryThetaAffineProjectedKernelDifferential.kernel b (q * q) r z τ := by
      simp only [kerPl, planar]; rw [← hτ'] 
    have h2 : liftPl (q := q) b F r ⟨p.1, p.2⟩ = shintaniVec (q := q) b F r τ := by
      simp only [liftPl, planar]; rw [← hτ']
    simp only [h1, h2, kerPl, liftPl, planar, hτ', Complex.star_def]
    ring

/-- **EQ-G, Stokes step.**  If the Green integrand is integrable on `fdo`, its integral vanishes. -/
theorem integral_greenDiff (b : Bool) {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) (hreg : RegularRep q F) (z : ℍ)
    (hint : MeasureTheory.IntegrableOn (greenDiff (q := q) b F z) ModularGroup.fdo) :
    ∫ τ in ModularGroup.fdo, greenDiff (q := q) b F z τ = 0 := by
  rw [integral_fdo_plane hint]
  have hint2 := integrableOn_fdo_plane hint
  have hint3 : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ =>
      dJuLine (kB b) (kerPl (q := q) b z) (liftPl (q := q) b F) p.1 p.2 +
        dJvLine (kB b) (kerPl (q := q) b z) (liftPl (q := q) b F) p.1 p.2) domP :=
    hint2.congr_fun (fun p hp => greenDiff_eq b hF hreg.continuous z p hp.2.2) isOpen_domP.measurableSet
  have hst := FdoStokes.integral_fdo_div (flux_theta b hF hreg.continuous z) hint3 (flux_decay b hF hreg z)
  rw [← hst]
  exact MeasureTheory.setIntegral_congr_fun isOpen_domP.measurableSet
    (fun p hp => greenDiff_eq b hF hreg.continuous z p hp.2.2)

end DirichletWeylBound.POS.GreenFdo
