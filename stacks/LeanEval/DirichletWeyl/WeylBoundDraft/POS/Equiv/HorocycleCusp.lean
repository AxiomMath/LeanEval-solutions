module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientGreen
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaDomainPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.MobiusLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HorocycleMean
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.EulerODE

set_option maxSynthPendingDepth 3

/-!
# Cusp zero modes of decaying Laplace eigenfunctions

A `Γ₀(N)`-invariant smooth Laplace eigenfunction `F` which decays at every cusp has vanishing
horocycle means in every width-normalised cusp chart: the mean solves the Euler ODE
(`hmean_ode`) and decays exponentially, hence vanishes (`euler_ode_decay_eq_zero`).
-/

@[expose] public section
noncomputable section
namespace DirichletWeylBound.POS
open Matrix.SpecialLinearGroup CuspWidthArithmetic CuspStabilizer CuspScaling KloostermanCosets
  CompactPoincareSeries MobiusLaplacian CompactEuclideanGreen CompactQuotientGreen
  CuspHorizontalPoincare ConformalLaplacian Complex Set Filter
open scoped MatrixGroups ContDiff Topology

section Scaling
variable (q : ℕ) [NeZero q]

theorem dilation_smul_coe (σ : SL2) (z : UpperHalfPlane) :
    ((mapGL ℝ (dilation q σ) • z : UpperHalfPlane) : ℂ) = (width q σ : ℂ) * z := by
  change ((dilation q σ • z : UpperHalfPlane) : ℂ) = _
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have h := (sqrt_width_pos q σ).ne'
  simp [dilation]
  have hh : (Real.sqrt (width q σ : ℝ) : ℂ) * (Real.sqrt (width q σ : ℝ) : ℂ) = (width q σ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
  linear_combination (z : ℂ) * hh

theorem mapGL_smul_coe (σ : SL2) (z : UpperHalfPlane) :
    ((mapGL ℝ σ • z : UpperHalfPlane) : ℂ) = PoincareSeries.mobius σ z := by
  rw [UpperHalfPlane.coe_smul]
  simp [PoincareSeries.mobius, UpperHalfPlane.num, UpperHalfPlane.denom]
  have hσ : UpperHalfPlane.σ (mapGL ℝ σ) = ContinuousAlgEquiv.refl ℝ ℂ := by
    simp [UpperHalfPlane.σ]
  rw [hσ]
  simp

theorem scaling_smul_coe (σ : SL2) (z : UpperHalfPlane) :
    ((scaling q σ • z : UpperHalfPlane) : ℂ) = PoincareSeries.mobius σ ((width q σ : ℂ) * z) := by
  rw [scaling, mul_smul, mapGL_smul_coe, dilation_smul_coe]

/-- The function `F` in the width-normalised chart at the cusp `σ`, as a function on `ℂ`. -/
def cuspChart (F : UpperHalfPlane → ℂ) (σ : SL2) : ℂ → ℂ :=
  fun z => coord F (PoincareSeries.mobius σ ((width q σ : ℂ) * z))

theorem smul_eq_cuspChart (F : UpperHalfPlane → ℂ) (σ : SL2) (z : UpperHalfPlane) :
    F (scaling q σ • z) = cuspChart q F σ (z : ℂ) := by
  have h := scaling_smul_coe q σ z
  have hpos : 0 < (PoincareSeries.mobius σ ((width q σ : ℂ) * (z : ℂ))).im := by
    rw [← h]; exact (scaling q σ • z).im_pos
  unfold cuspChart coord
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
  congr 1
  ext
  simpa using h

theorem line_eq_cuspChart (F : UpperHalfPlane → ℂ) (σ : SL2) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    line (q := q) F σ y hy x = cuspChart q F σ ((x:ℂ) + (y:ℂ) * Complex.I) := by
  have hz : (point x y hy : ℂ) = (x:ℂ) + (y:ℂ) * Complex.I := by
    simp [point, Complex.ext_iff]
  unfold line
  rw [smul_eq_cuspChart q F σ, hz]

theorem mobius_mem_upper (σ : SL2) {z : ℂ} (hz : z ∈ upper) :
    PoincareSeries.mobius σ ((width q σ : ℂ) * z) ∈ upper := by
  have := scaling_smul_coe q σ ⟨z, hz⟩
  rw [← this]; exact (scaling q σ • (⟨z, hz⟩ : UpperHalfPlane)).im_pos

theorem contDiffOn_cuspChart {F : UpperHalfPlane → ℂ} (hsm : ContDiffOn ℝ ∞ (coord F) upper) (σ : SL2) :
    ContDiffOn ℝ ∞ (cuspChart q F σ) upper := by
  have hmaps : ∀ z ∈ upper, PoincareSeries.mobius σ ((width q σ : ℂ) * z) ∈ upper := by
    intro z hz
    have := scaling_smul_coe q σ ⟨z, hz⟩
    rw [← this]; exact (scaling q σ • (⟨z, hz⟩ : UpperHalfPlane)).im_pos
  have hmob : ContDiffOn ℝ ∞ (fun z : ℂ => PoincareSeries.mobius σ ((width q σ : ℂ) * z)) upper := by
    intro z hz
    have hw : (width q σ : ℂ) * z ∈ upper := by
      have := width_pos q σ
      simp only [upper, mem_setOf_eq, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
        zero_mul, add_zero] at hz ⊢
      positivity
    have h1 : ContDiffAt ℂ ∞ (fun z : ℂ => PoincareSeries.mobius σ ((width q σ : ℂ) * z)) z :=
      (smooth_mobius σ hw).comp z (contDiffAt_const.mul contDiffAt_id)
    exact (h1.restrict_scalars ℝ).contDiffWithinAt
  exact hsm.comp hmob hmaps

theorem cuspChart_periodic {F : UpperHalfPlane → ℂ}
    (hinv : ∀ γ : CongruenceSubgroup.Gamma0 q, ∀ z, F (γ • z) = F z) (σ : SL2) :
    ∀ z ∈ upper, cuspChart q F σ (z + 1) = cuspChart q F σ z := by
  intro z hz
  have hF : ∀ g : CongruenceSubgroup.Gamma0 q, ∀ z, F (g • z) =
      KloostermanCosets.nebentypus (1 : DirichletCharacter ℂ q) g * F z := by
    intro g z
    rw [hinv]
    simp [KloostermanCosets.nebentypus, MulChar.one_apply (KloostermanCosets.Gamma0Map_isUnit g)]
  have hs : CuspNebentypus.Singular (1 : DirichletCharacter ℂ q) σ := by
    intro g _
    simp [KloostermanCosets.nebentypus, MulChar.one_apply (KloostermanCosets.Gamma0Map_isUnit g)]
  have := CuspCoordinateAutomorphy.periodic (1 : DirichletCharacter ℂ q) hF σ hs ⟨z, hz⟩
  unfold CuspCoordinateAutomorphy.coordinate at this
  rw [smul_eq_cuspChart q F σ, smul_eq_cuspChart q F σ] at this
  simpa [add_comm] using this

theorem cuspChart_eigen {F : UpperHalfPlane → ℂ} (hsm : ContDiffOn ℝ ∞ (coord F) upper) {lam : ℂ}
    (heig : ∀ z, Delta F z = lam * F z) (σ : SL2) :
    ∀ z ∈ upper, hypLap (cuspChart q F σ) z = lam * cuspChart q F σ z := by
  intro z hz
  set W : ℂ := (width q σ : ℂ) with hW
  have hWpos : 0 < (width q σ : ℝ) := by exact_mod_cast width_pos q σ
  have hwz : W * z ∈ upper := by
    simp only [hW, upper, mem_setOf_eq, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero] at hz ⊢
    positivity
  have hmem : PoincareSeries.mobius σ (W * z) ∈ upper := mobius_mem_upper q σ hz
  have hf : ContDiffAt ℝ 2 (coord F ∘ PoincareSeries.mobius σ) (W * z) := by
    have h1 : ContDiffAt ℝ 2 (coord F) (PoincareSeries.mobius σ (W * z)) :=
      (hsm.contDiffAt (upper_open.mem_nhds hmem)).of_le (by simp)
    exact h1.comp _ ((smooth_mobius σ hwz).restrict_scalars ℝ)
  have hm : ContDiffAt ℂ 2 (fun z : ℂ => W * z) z := (contDiffAt_const.mul contDiffAt_id)
  have hc := lap_comp (f := coord F ∘ PoincareSeries.mobius σ) (m := fun z : ℂ => W * z) (z := z) hf hm
  have hd : deriv (fun z : ℂ => W * z) z = W := by simp
  rw [hd] at hc
  have hnorm : (‖W‖ ^ 2 : ℝ) = (width q σ : ℝ) ^ 2 := by
    simp [hW]
  have himz : (W * z).im = (width q σ : ℝ) * z.im := by simp [hW]
  have h1 : hypLap (cuspChart q F σ) z = hypLap (coord F ∘ PoincareSeries.mobius σ) (W * z) := by
    unfold hypLap
    change (z.im : ℂ)^2 * lap (coord F ∘ PoincareSeries.mobius σ ∘ fun z => W * z) z = _
    rw [show (coord F ∘ PoincareSeries.mobius σ ∘ fun z => W * z) =
      (coord F ∘ PoincareSeries.mobius σ) ∘ fun z => W * z from rfl, hc, hnorm, himz]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [h1]
  have hdm := hypLap_mobius σ hwz (hf := (hsm.contDiffAt (upper_open.mem_nhds hmem)).of_le
    (by simp))
  rw [hdm]
  have := heig (σ • (⟨W * z, hwz⟩ : UpperHalfPlane))
  unfold Delta at this
  have e : PoincareSeries.mobius σ (W * z) = ((σ • (⟨W * z, hwz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    coe_mobius σ ⟨W * z, hwz⟩
  rw [e, this]
  show _ = lam * coord F (PoincareSeries.mobius σ (W * z))
  rw [e, coord_coe]

theorem norm_cuspChart_le {F : UpperHalfPlane → ℂ} (σ : SL2) {A b Y : ℝ}
    (hdec : ∀ z : UpperHalfPlane, Y ≤ z.im → ‖F (σ • z)‖ ≤ A * Real.exp (-b * z.im))
    {z : ℂ} (hz : z ∈ upper) (hY : Y ≤ (width q σ : ℝ) * z.im) :
    ‖cuspChart q F σ z‖ ≤ A * Real.exp (-(b * (width q σ : ℝ)) * z.im) := by
  have hwz : (width q σ : ℂ) * z ∈ upper := by
    have := width_pos q σ
    simp only [upper, mem_setOf_eq, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero] at hz ⊢
    positivity
  have himz : ((width q σ : ℂ) * z).im = (width q σ : ℝ) * z.im := by simp
  have e : PoincareSeries.mobius σ ((width q σ : ℂ) * z) =
      ((σ • (⟨(width q σ : ℂ) * z, hwz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    coe_mobius σ ⟨(width q σ : ℂ) * z, hwz⟩
  have hc : cuspChart q F σ z = F (σ • (⟨(width q σ : ℂ) * z, hwz⟩ : UpperHalfPlane)) := by
    unfold cuspChart
    rw [e, coord_coe]
  rw [hc]
  have him' : (⟨(width q σ : ℂ) * z, hwz⟩ : UpperHalfPlane).im = (width q σ : ℝ) * z.im := himz
  have := hdec ⟨(width q σ : ℂ) * z, hwz⟩ (by rw [him']; exact hY)
  rw [him'] at this
  calc _ ≤ _ := this
    _ = _ := by ring_nf

/-- The horocycle mean of a decaying periodic eigenfunction vanishes at every positive height. -/
theorem hmean_cuspChart_eq_zero {F : UpperHalfPlane → ℂ}
    (hsm : ContDiffOn ℝ ∞ (coord F) upper)
    (hinv : ∀ γ : CongruenceSubgroup.Gamma0 q, ∀ z, F (γ • z) = F z)
    (hdec : TernaryThetaDomainPairing.AllCuspDecay F) {lam : ℂ}
    (heig : ∀ z, Delta F z = lam * F z) (σ : SL2) {y : ℝ} (hy : 0 < y) :
    hmean (cuspChart q F σ) y = 0 := by
  obtain ⟨A, hA, b, hb, Y, hY⟩ := hdec σ
  have hG := contDiffOn_cuspChart q hsm σ
  obtain ⟨hC2, hode⟩ := hmean_ode hG (cuspChart_periodic q hinv σ) (cuspChart_eigen q hsm heig σ)
  have hW1 : (1 : ℝ) ≤ (width q σ : ℝ) := by exact_mod_cast width_pos q σ
  refine euler_ode_decay_eq_zero (c := -lam) hC2 (fun y hy => by simpa using hode y hy)
    (A := A) (b := b * (width q σ : ℝ)) (Y := max Y 1) (by positivity) ?_ y hy
  intro y hy1
  have hy0 : 0 < y := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hy1)
  have hYy : Y ≤ (width q σ : ℝ) * y := by
    have := (le_max_left Y 1).trans hy1
    nlinarith
  have hb' : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖cuspChart q F σ ((x:ℂ) + (y:ℂ) * Complex.I)‖
      ≤ A * Real.exp (-(b * (width q σ : ℝ)) * y) := by
    intro x _
    have := norm_cuspChart_le q σ (A := A) (b := b) (Y := Y) hY (chart_mem_upper (x := x) hy0)
      (by simpa using hYy)
    simpa using this
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun x : ℝ => cuspChart q F σ ((x:ℂ) + (y:ℂ) * Complex.I)) (C := A * Real.exp (-(b * (width q σ : ℝ)) * y))
    hb'
  simpa [hmean] using this

/-- A smooth `Γ₀(q)`-invariant Laplace eigenfunction decaying at every cusp has the a.e. cusp zero modes
(for the trivial character). -/
theorem aeZeroMode_of_eigen_decay {F : UpperHalfPlane → ℂ}
    (hsm : ContDiffOn ℝ ∞ (coord F) upper)
    (hinv : ∀ γ : CongruenceSubgroup.Gamma0 q, ∀ z, F (γ • z) = F z)
    (hdec : TernaryThetaDomainPairing.AllCuspDecay F) {lam : ℂ}
    (heig : ∀ z, Delta F z = lam * F z) :
    CuspidalZeroMode.AEZeroMode (1 : DirichletCharacter ℂ q) F := by
  refine CuspidalZeroMode.smooth_zeroMode _ F ?_ ?_
  · intro i _ y hy
    have := hmean_cuspChart_eq_zero q hsm hinv hdec heig (RationalCuspAtlas.matrix i) hy
    simpa only [hmean, line_eq_cuspChart] using this
  · intro i y hy
    rw [CuspTailEnergy.slice_eq_line F _ y hy]
    have hfun : line (q := q) F (RationalCuspAtlas.matrix i) y hy =
        (cuspChart q F (RationalCuspAtlas.matrix i)) ∘ (fun x : ℝ => (x:ℂ) + (y:ℂ) * Complex.I) :=
      funext fun x => line_eq_cuspChart q F _ hy x
    rw [hfun, ← contDiffOn_univ]
    exact ((contDiffOn_cuspChart q hsm _).of_le (by simp)).comp
      (Complex.ofRealCLM.contDiff.add contDiff_const : ContDiff ℝ 1 fun x : ℝ => (x:ℂ) + (y:ℂ) * Complex.I).contDiffOn
      (fun x _ => chart_mem_upper hy)

end Scaling

end DirichletWeylBound.POS
