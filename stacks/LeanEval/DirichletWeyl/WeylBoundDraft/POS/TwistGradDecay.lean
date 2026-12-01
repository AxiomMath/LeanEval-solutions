module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.DomainOfSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualClassicalThetaLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalClassicalGaussTwist
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClassicalTwistTileDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClassicalTwistCuspDecay

set_option maxSynthPendingDepth 3

/-!
# Gradient decay of the Gauss twist at every cusp
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex EffectiveNebentypus AutomorphicLaplacian
open scoped MatrixGroups
open CuspWidthArithmetic CuspTailEnergy CompactQuotientGreen

variable {q : ℕ} [NeZero q]

open CompactPoincareSeries in
/-- Invariance of the hyperbolic gradient `y ‖∇f‖` under `SL₂(ℤ)` (the inequality we need). -/
lemma hyp_mobius_le (g : SL(2,ℤ)) (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ upper)
    (hf : DifferentiableAt ℝ f (PoincareSeries.mobius g z)) :
    (PoincareSeries.mobius g z).im * ‖fderiv ℝ f (PoincareSeries.mobius g z)‖ ≤
      z.im * ‖fderiv ℝ (f ∘ PoincareSeries.mobius g) z‖ := by
  have hm := MobiusLaplacian.hasDerivAt_mobius g hz
  set D : ℂ := (g 1 0 : ℂ) * z + (g 1 1 : ℂ) with hD
  have hDne : D ≠ 0 := PoincareSeries.denominator_ne_zero g ⟨z, hz⟩
  have hcomp := hf.hasFDerivAt.comp z (hm.hasFDerivAt.restrictScalars ℝ)
  rw [hcomp.fderiv]
  have hbd : ‖fderiv ℝ f (PoincareSeries.mobius g z)‖ ≤
      ‖(fderiv ℝ f (PoincareSeries.mobius g z)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (1 / D ^ 2)).restrictScalars ℝ)‖ * ‖D‖ ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 := ContinuousLinearMap.le_opNorm
      ((fderiv ℝ f (PoincareSeries.mobius g z)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (1 / D ^ 2)).restrictScalars ℝ)) (D ^ 2 * v)
    have h2 : ((fderiv ℝ f (PoincareSeries.mobius g z)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (1 / D ^ 2)).restrictScalars ℝ)) (D ^ 2 * v)
        = fderiv ℝ f (PoincareSeries.mobius g z) v := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      congr 1
      field_simp
    rw [h2] at h1
    simpa [norm_mul, norm_pow, mul_comm, mul_assoc, mul_left_comm] using h1
  have him : (PoincareSeries.mobius g z).im = z.im / ‖D‖ ^ 2 := by
    have hi := PoincareSeries.im_smul_eq_div_norm_sq g (⟨z,hz⟩ : UpperHalfPlane)
    change (PoincareSeries.mobius g (⟨z,hz⟩ : UpperHalfPlane)).im = _
    rw [MobiusLaplacian.coe_mobius]
    exact hi
  have hDpos : 0 < ‖D‖ ^ 2 := by positivity
  rw [him, div_mul_eq_mul_div, div_le_iff₀ hDpos]
  have hzpos : 0 ≤ z.im := le_of_lt hz
  calc z.im * ‖fderiv ℝ f (PoincareSeries.mobius g z)‖
      ≤ z.im * (‖(fderiv ℝ f (PoincareSeries.mobius g z)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (1 / D ^ 2)).restrictScalars ℝ)‖ * ‖D‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hbd hzpos
    _ = _ := by ring

/-- A real-linear map `ℂ → ℂ` is controlled by its values on `a` and `a i`. -/
lemma opNorm_mul_le (L : ℂ →L[ℝ] ℂ) {a : ℝ} (ha : 0 < a) :
    ‖L‖ * a ≤ ‖L (a : ℂ)‖ + ‖L ((a : ℂ) * Complex.I)‖ := by
  have h : ‖L‖ ≤ (‖L (a : ℂ)‖ + ‖L ((a : ℂ) * Complex.I)‖) / a := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : v = (v.re / a) • (a : ℂ) + (v.im / a) • ((a : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [ha.ne']
    have h1 : L v = (v.re / a) • L (a : ℂ) + (v.im / a) • L ((a : ℂ) * Complex.I) := by
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [abs_div, abs_of_pos ha]
    have hr : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
    have hi : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
    have e1 : |v.re| / a * ‖L (a : ℂ)‖ ≤ ‖v‖ / a * ‖L (a : ℂ)‖ := by gcongr
    have e2 : |v.im| / a * ‖L ((a : ℂ) * Complex.I)‖ ≤ ‖v‖ / a * ‖L ((a : ℂ) * Complex.I)‖ := by gcongr
    calc _ ≤ ‖v‖ / a * ‖L (a : ℂ)‖ + ‖v‖ / a * ‖L ((a : ℂ) * Complex.I)‖ := add_le_add e1 e2
      _ = _ := by ring
  calc ‖L‖ * a ≤ (‖L (a : ℂ)‖ + ‖L ((a : ℂ) * Complex.I)‖) / a * a := by gcongr
    _ = _ := by field_simp

open CuspScaling CuspWidthArithmetic Matrix.SpecialLinearGroup in
/-- The width-normalised scaling matrix acts as `z ↦ σ • (w z)`. -/
lemma scaling_coe (σ : SL(2,ℤ)) (ζ : ℍ) :
    ∃ ζ' : ℍ, (ζ' : ℂ) = (width (q*q) σ : ℝ) * ζ ∧ scaling (q*q) σ • ζ = σ • ζ' := by
  refine ⟨mapGL ℝ (dilation (q*q) σ) • ζ, ?_, ?_⟩
  · have hw : (0:ℝ) < (width (q*q) σ : ℝ) := by exact_mod_cast width_pos (q*q) σ
    have hs := Real.sq_sqrt hw.le
    have hsp := Real.sqrt_pos.mpr hw
    refine (UpperHalfPlane.coe_specialLinearGroup_apply (dilation (q*q) σ) ζ).trans ?_
    simp only [dilation, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    have hc : ((Real.sqrt (width (q*q) σ : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsp.ne'
    have hs' : ((Real.sqrt (width (q*q) σ : ℝ) : ℝ) : ℂ) ^ 2 = ((width (q*q) σ : ℝ) : ℂ) := by
      exact_mod_cast hs
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_zero, mul_zero, zero_add,
      add_zero, Complex.ofReal_inv, zero_mul]
    rw [div_inv_eq_mul, ← hs']
    ring
  · simp only [scaling]
    rw [mul_smul]
    rfl

/-- The hyperbolic gradient `y ‖∇F‖` of the Gauss twist decays exponentially at every cusp
(from `ClassicalTwistCuspDecay.mixed_exp_decay`: mixed `x`/`y`-jets of the cusp slices; `y ‖∇(F∘σ)‖`
is invariant under `σ ∈ SL₂(ℤ)` and under the width scaling up to the factor `y`). -/
theorem twist_hypGradNorm_decay (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
    (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    TernaryThetaDomainPairing.AllCuspDecay (hypGradNorm (OriginalGaussTwist.function χ u lam he)) := by
  intro σ
  have hw : (0:ℝ) < (width (q*q) σ : ℝ) := by exact_mod_cast width_pos (q*q) σ
  set w : ℝ := (width (q*q) σ : ℝ) with hwdef
  obtain ⟨C1, hC1, h1⟩ := ClassicalTwistCuspDecay.mixed_exp_decay χ u lam he hc σ 1 0
  obtain ⟨C2, hC2, h2⟩ := ClassicalTwistCuspDecay.mixed_exp_decay χ u lam he hc σ 0 1
  refine ⟨(C1+C2)*(8/Real.pi), by positivity, Real.pi/(8*w), by positivity, w, ?_⟩
  intro z hz
  set F := OriginalGaussTwist.function χ u lam he with hF
  have hsm := OriginalGaussTwist.smooth χ u lam he
  have hcoe : PoincareSeries.mobius σ (z : ℂ) = ((σ • z : ℍ) : ℂ) := MobiusLaplacian.coe_mobius σ z
  have hzup : (z : ℂ) ∈ CompactPoincareSeries.upper := z.im_pos
  have hmem : PoincareSeries.mobius σ (z : ℂ) ∈ CompactPoincareSeries.upper := by
    rw [hcoe]; exact (σ • z).im_pos
  have hdiff : DifferentiableAt ℝ (coord F) (PoincareSeries.mobius σ (z : ℂ)) :=
    (hsm.contDiffAt (CompactEuclideanGreen.upper_open.mem_nhds hmem)).differentiableAt (by simp)
  set Φ : ℂ → ℂ := coord F ∘ PoincareSeries.mobius σ with hΦ
  have hm := MobiusLaplacian.hasDerivAt_mobius σ hzup
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (z : ℂ)) (z : ℂ) :=
    (hdiff.hasFDerivAt.comp (z : ℂ) (hm.hasFDerivAt.restrictScalars ℝ)).differentiableAt.hasFDerivAt
  set L := fderiv ℝ Φ (z : ℂ) with hLdef
  have hinv := hyp_mobius_le σ (coord F) hzup hdiff
  have hgoal : ‖hypGradNorm F (σ • z)‖ = (σ • z).im * ‖fderiv ℝ (coord F) ((σ • z : ℍ) : ℂ)‖ := by
    rw [hypGradNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (σ • z).im_pos.le (norm_nonneg _)
  have himeq : (PoincareSeries.mobius σ (z : ℂ)).im = (σ • z).im := by rw [hcoe]; rfl
  rw [hgoal]
  rw [himeq] at hinv
  rw [← hcoe]
  -- the slice formula
  have hE : ∀ x y : ℝ, 0 < y →
      slice (q:=q*q) F σ y x = Φ ((w : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    intro x y hy
    obtain ⟨ζ', hζ', hs⟩ := scaling_coe (q:=q) σ (UpperHalfPlane.ofComplex ⟨x, y⟩)
    have hof : ((UpperHalfPlane.ofComplex ⟨x, y⟩ : ℍ) : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
      apply Complex.ext <;> simp
    unfold slice
    rw [hs, hΦ, Function.comp_apply, ← hof, ← hζ', MobiusLaplacian.coe_mobius, coord_coe]
  set x' : ℝ := z.re / w with hx'
  set y' : ℝ := z.im / w with hy'
  have hy1 : 1 ≤ y' := by rw [hy']; exact (le_div_iff₀ hw).mpr (by simpa using hz)
  have hy0 : 0 < y' := by linarith
  have hpt : (w : ℂ) * ((x' : ℂ) + (y' : ℂ) * Complex.I) = (z : ℂ) := by
    apply Complex.ext <;> simp [hx', hy'] <;> field_simp
  have hL' : HasFDerivAt Φ L ((w : ℂ) * ((x' : ℂ) + (y' : ℂ) * Complex.I)) := by rw [hpt]; exact hΦd
  -- x-derivative
  have hcx : HasDerivAt (fun a : ℝ => (w : ℂ) * ((a : ℂ) + (y' : ℂ) * Complex.I)) (w : ℂ) x' := by
    have := (((hasDerivAt_id x').ofReal_comp).add_const ((y' : ℂ) * Complex.I)).const_mul (w : ℂ)
    simpa using this
  have hx := hL'.comp_hasDerivAt x' hcx
  have hx2 : HasDerivAt (fun a : ℝ => slice (q:=q*q) F σ y' a) (L (w : ℂ)) x' := by
    refine hx.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a => ?_)
    exact hE a y' hy0
  have hbx := h1 x' y' hy1
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at hbx
  rw [hx2.deriv] at hbx
  -- y-derivative
  have hcy : HasDerivAt (fun b : ℝ => (w : ℂ) * ((x' : ℂ) + (b : ℂ) * Complex.I)) ((w : ℂ) * Complex.I) y' := by
    have := ((((hasDerivAt_id y').ofReal_comp).mul_const Complex.I).const_add (x' : ℂ)).const_mul (w : ℂ)
    simpa using this
  have hL'' : HasFDerivAt Φ L ((w : ℂ) * ((x' : ℂ) + (y' : ℂ) * Complex.I)) := hL'
  have hy := hL''.comp_hasDerivAt y' hcy
  have hy2 : HasDerivAt (fun b : ℝ => slice (q:=q*q) F σ b x') (L ((w : ℂ) * Complex.I)) y' := by
    refine hy.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy0] with b hb
    exact hE x' b hb
  have hby := h2 x' y' hy1
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at hby
  rw [hy2.deriv] at hby
  -- assemble
  have hop := opNorm_mul_le L hw
  have hzim : z.im = w * y' := by rw [hy']; field_simp
  set E := Real.exp (-(Real.pi/4) * y') with hEdef
  have hLb : ‖L‖ * w ≤ (C1 + C2) * E := by
    have := add_le_add hbx hby
    linarith
  have hexp : Real.exp (-(Real.pi/(8*w)) * z.im) = Real.exp (-(Real.pi/8) * y') := by
    congr 1; rw [hzim]; field_simp
  have hE2 : E = Real.exp (-(Real.pi/8) * y') * Real.exp (-(Real.pi/8) * y') := by
    rw [hEdef, ← Real.exp_add]; congr 1; ring
  have ht : y' * Real.exp (-(Real.pi/8) * y') ≤ 8 / Real.pi := by
    have hpi := Real.pi_pos
    set t := Real.pi / 8 * y' with ht
    have h1 := Real.add_one_le_exp t
    have h2 : t * Real.exp (-t) ≤ 1 := by
      have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-t)]
    have h3 : y' * Real.exp (-(Real.pi/8) * y') = (8 / Real.pi) * (t * Real.exp (-t)) := by
      rw [ht]; field_simp
    rw [h3]
    calc _ ≤ (8 / Real.pi) * 1 := by gcongr
      _ = _ := by ring
  rw [hexp]
  calc (σ • z).im * ‖fderiv ℝ (coord F) (PoincareSeries.mobius σ (z : ℂ))‖ ≤ z.im * ‖L‖ := hinv
    _ = y' * (‖L‖ * w) := by rw [hzim]; ring
    _ ≤ y' * ((C1 + C2) * E) := by gcongr
    _ = (C1 + C2) * ((y' * Real.exp (-(Real.pi/8) * y')) * Real.exp (-(Real.pi/8) * y')) := by
        rw [hE2]; ring
    _ ≤ (C1 + C2) * ((8 / Real.pi) * Real.exp (-(Real.pi/8) * y')) := by gcongr
    _ = _ := by ring

end DirichletWeylBound.POS
