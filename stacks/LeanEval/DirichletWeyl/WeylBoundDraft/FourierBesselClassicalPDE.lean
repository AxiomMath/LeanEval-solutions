module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspBesselSmooth

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourierBesselClassicalPDE
open Complex Filter BesselKSpatialJets FourierBesselSpatialJets FourierBesselAllJets FourierBesselSmoothSynthesis
open scoped Topology

/-- First all-order radial jet is the actual original first radial derivative. -/
theorem radialJet_one (ν : ℂ) {A y : ℝ} (hA : 0 < A) (hy : 0 < y) :
    radialJet 1 ν (1/2) A y = radial1 ν A y :=
  (hasDerivAt_radialJet 0 ν (1/2) hA hy).unique (hasDerivAt_radial ν hA hy)

/-- Second all-order radial jet is the actual original second radial derivative. -/
theorem radialJet_two (ν : ℂ) {A y : ℝ} (hA : 0 < A) (hy : 0 < y) :
    radialJet 2 ν (1/2) A y = radial2 ν A y := by
  have h : radialJet 1 ν (1/2) A =ᶠ[𝓝 y] radial1 ν A := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact radialJet_one ν hA hz
  exact (hasDerivAt_radialJet 1 ν (1/2) hA hy).deriv.symm.trans
    (h.deriv_eq.trans (hasDerivAt_radial1 ν hA hy).deriv)

/-- Literal separated-mode eigenfunction equation for the all-order jet convention. -/
theorem mixedJet_eigen {n : ℤ} (hn : n ≠ 0) (ν : ℂ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    -(p.2:ℂ)^2 * (mixedJet n ν 2 0 p + mixedJet n ν 0 2 p) =
      (1/4-ν^2) * mixedJet n ν 0 0 p := by
  have h := mode_eigenvalue hn ν p hp
  simp only [mixedJet,radialJet_two ν (frequency_pos hn) hp]
  simpa only [radialJet,
    pow_zero,one_mul,modeJet,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.isValue,
    Matrix.cons_val,Matrix.cons_val_fin_one,radial,mul_assoc,mul_left_comm,mul_comm] using h

/-- The literal zero-excluded weighted jets obey the same eigenfunction equation. -/
theorem weightedJet_eigen (ν : ℂ) (c : ℤ → ℂ) (n : ℤ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    -(p.2:ℂ)^2 * (weightedJet ν c n 2 0 p + weightedJet ν c n 0 2 p) =
      (1/4-ν^2) * weightedJet ν c n 0 0 p := by
  by_cases hn : n = 0
  · simp only [weightedJet,ite_eq_left hn,add_zero,mul_zero]
  · simp only [weightedJet,ite_eq_right hn]
    linear_combination c n * mixedJet_eigen hn ν hp

/-- Actual second horizontal derivative of the genuinely convergent synthesis. -/
theorem partial_xx (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    deriv (deriv (fun x => synthesis ν c (x,y))) x = seriesJet ν c 2 0 (x,y) := by
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using mixed_iteratedDeriv_synthesis ν hc 2 0 x hy

/-- Actual second vertical derivative of the genuinely convergent synthesis. -/
theorem partial_yy (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    deriv (deriv (fun y => synthesis ν c (x,y))) y = seriesJet ν c 0 2 (x,y) := by
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using mixed_iteratedDeriv_synthesis ν hc 0 2 x hy

/-- Classical nonnegative hyperbolic Laplacian of the actual K synthesis. -/
theorem synthesis_eigen (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c)
    (p : ℝ × ℝ) (hp : 0 < p.2) :
    EisensteinLaplacian.hyperbolicLaplacian (synthesis ν c) p = (1/4-ν^2)*synthesis ν c p := by
  rw [EisensteinLaplacian.hyperbolicLaplacian,partial_xx ν hc p.1 hp,partial_yy ν hc p.1 hp]
  unfold seriesJet
  have hxx := (summable_norm_seriesJet ν hc 2 0 hp).of_norm
  have hyy := (summable_norm_seriesJet ν hc 0 2 hp).of_norm
  rw [← hxx.tsum_add hyy,← tsum_mul_left]
  simp_rw [weightedJet_eigen ν c _ hp]
  rw [tsum_mul_left]
  rfl

/-- The actual original canonical-order cusp synthesis satisfies its real eigenvalue PDE. -/
theorem original {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : AutomorphicLaplacian.Domain (EffectiveNebentypus.character χ) (EffectiveNebentypus.norm_character χ))
    (lam : ℝ) (he : AutomorphicLaplacian.laplacian (EffectiveNebentypus.character χ)
      (EffectiveNebentypus.norm_character χ) u = (lam:ℂ) • u.val)
    (i : RationalCuspAtlas.Orbits q) (hs : CuspNebentypus.Singular χ (RationalCuspAtlas.matrix i))
    (p : ℝ × ℝ) (hp : 0 < p.2) :
    EisensteinLaplacian.hyperbolicLaplacian (OriginalCuspBesselSmooth.function χ u lam he i hs) p =
      (lam:ℂ)*OriginalCuspBesselSmooth.function χ u lam he i hs p := by
  have h := synthesis_eigen (Complex.sqrt (1/4-(lam:ℂ)))
    (OriginalCuspBesselSmooth.coefficient_subexponential χ u lam he i hs) p hp
  have hsqrt : (Complex.sqrt (1/4-(lam:ℂ)))^2 = 1/4-(lam:ℂ) :=
    Complex.cpow_nat_inv_pow _ (by norm_num : (2:ℕ) ≠ 0)
  simpa only [hsqrt,sub_sub_cancel,OriginalCuspBesselSmooth.function] using h

end DirichletWeylBound.FourierBesselClassicalPDE
