module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HorocycleCusp
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.EulerODEAffine

set_option maxSynthPendingDepth 3

/-!
# Constant terms of Laplace eigenfunctions have no affine part (route E)

For a smooth `Γ₀(N)`-invariant Laplace eigenfunction `M` (`Δ M = λ M`, `λ ≠ 0`), the horocycle mean of `M` in the
width-normalised chart at the cusp `σ∞` solves the Euler equation `y² c'' + λ c = 0` (`E1`, from `hmean_ode`).
A solution of the form `α + β y + O(e^{-κ y})` has `α = β = 0` (`E2`, `euler_ode_affine_zero`, proved in `EulerODEAffine.lean`).
Consequently, if `M(σ z) = A + (Im z) B + O(e^{-κ Im z})` (a cusp split) then `A = B = 0`
(`cuspSplit_coeffs_zero_of_eigen`); this replaces the seesaw identity for the vanishing of the
`K₀ᵃ`, `K₀ᵇ` pairings in `kernel_cusp_pairing_zero`.
-/

@[expose] public section
noncomputable section
namespace DirichletWeylBound.POS
open Matrix.SpecialLinearGroup CuspWidthArithmetic CuspStabilizer CuspScaling KloostermanCosets
  CompactPoincareSeries MobiusLaplacian CompactEuclideanGreen CompactQuotientGreen
  CuspHorizontalPoincare ConformalLaplacian Complex Set Filter
open scoped MatrixGroups ContDiff Topology

section
variable (N : ℕ) [NeZero N]

theorem cuspChart_eq_smul {F : UpperHalfPlane → ℂ} (σ : SL2) {z : ℂ} (hz : z ∈ upper) :
    ∃ hwz : (width N σ : ℂ) * z ∈ upper,
      cuspChart N F σ z = F (σ • (⟨(width N σ : ℂ) * z, hwz⟩ : UpperHalfPlane)) := by
  have hwz : (width N σ : ℂ) * z ∈ upper := by
    have := width_pos N σ
    simp only [upper, mem_setOf_eq, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero] at hz ⊢
    positivity
  refine ⟨hwz, ?_⟩
  have e : PoincareSeries.mobius σ ((width N σ : ℂ) * z) =
      ((σ • (⟨(width N σ : ℂ) * z, hwz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    coe_mobius σ ⟨(width N σ : ℂ) * z, hwz⟩
  unfold cuspChart
  rw [e, coord_coe]

/-- **(E1 + E3)** If a smooth `Γ₀(N)`-invariant eigenfunction `M` (`Δ M = λ M`, `λ ≠ 0`) has a cusp split
`M(σ z) = A + (Im z) B + O(e^{-κ Im z})` at the cusp `σ∞`, then `A = B = 0`. -/
theorem cuspSplit_coeffs_zero_of_eigen {M : UpperHalfPlane → ℂ}
    (hsm : ContDiffOn ℝ ∞ (coord M) upper)
    (hinv : ∀ γ : CongruenceSubgroup.Gamma0 N, ∀ z, M (γ • z) = M z) {lam : ℂ} (hlam : lam ≠ 0)
    (heig : ∀ z, Delta M z = lam * M z) (σ : SL2) {A B : ℂ} {D κ Y : ℝ} (hκ : 0 < κ)
    (hrem : ∀ z : UpperHalfPlane, Y ≤ z.im →
      ‖M (σ • z) - A - (z.im : ℂ) * B‖ ≤ D * Real.exp (-κ * z.im)) :
    A = 0 ∧ B = 0 := by
  set w : ℝ := (width N σ : ℝ) with hw
  have hw1 : (1 : ℝ) ≤ w := by rw [hw]; exact_mod_cast width_pos N σ
  have hG := contDiffOn_cuspChart N hsm σ
  obtain ⟨hC2, hode⟩ := hmean_ode hG (cuspChart_periodic N hinv σ) (cuspChart_eigen N hsm heig σ)
  set Y0 : ℝ := max Y 1 with hY0
  have hY1 : (1 : ℝ) ≤ Y0 := le_max_right _ _
  have key := euler_ode_affine_zero (c := hmean (cuspChart N M σ)) (lam := lam) hlam (Y := Y0)
    (hC2.mono (fun y hy => lt_of_lt_of_le one_pos (hY1.trans hy.le)))
    (fun y hy => by
      have := hode y (lt_of_lt_of_le one_pos (hY1.trans hy.le))
      linear_combination this)
    (α := A) (β := (w : ℂ) * B) (D := D) (κ := κ * w) (by positivity) ?_
  · refine ⟨key.1, ?_⟩
    have := key.2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by exact_mod_cast h : w = 0) (by linarith)
    · exact h
  · intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le one_pos (hY1.trans hy)
    have hYy : Y ≤ w * y := by
      have := (le_max_left Y 1).trans hy
      nlinarith
    have hb' : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
        ‖cuspChart N M σ ((x : ℂ) + (y : ℂ) * Complex.I) - (A + (y : ℂ) * ((w : ℂ) * B))‖
          ≤ D * Real.exp (-(κ * w) * y) := by
      intro x _
      obtain ⟨hwz, hc⟩ := cuspChart_eq_smul N (F := M) σ (chart_mem_upper (x := x) hy0)
      rw [hc]
      have him : (⟨(width N σ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I), hwz⟩ : UpperHalfPlane).im = w * y := by
        change ((width N σ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)).im = _
        simp [hw]
      have := hrem ⟨(width N σ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I), hwz⟩ (by rw [him]; exact hYy)
      rw [him] at this
      have e : M (σ • (⟨(width N σ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I), hwz⟩ : UpperHalfPlane)) -
          (A + (y : ℂ) * ((w : ℂ) * B)) = M (σ • (⟨(width N σ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I), hwz⟩ :
            UpperHalfPlane)) - A - ((w * y : ℝ) : ℂ) * B := by push_cast; ring
      rw [e]
      calc _ ≤ _ := this
        _ = _ := by ring_nf
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun x : ℝ => cuspChart N M σ ((x : ℂ) + (y : ℂ) * Complex.I) - (A + (y : ℂ) * ((w : ℂ) * B)))
      (C := D * Real.exp (-(κ * w) * y)) hb'
    have h2 : (∫ x in (0 : ℝ)..1, (cuspChart N M σ ((x : ℂ) + (y : ℂ) * Complex.I) -
        (A + (y : ℂ) * ((w : ℂ) * B)))) = hmean (cuspChart N M σ) y - (A + (y : ℂ) * ((w : ℂ) * B)) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_chart hG.continuousOn hy0)
        intervalIntegrable_const]
      simp [hmean]
    rw [h2] at h1
    simp only [sub_zero, abs_one, mul_one] at h1
    calc _ = ‖hmean (cuspChart N M σ) y - (A + (y : ℂ) * ((w : ℂ) * B))‖ := by ring_nf
      _ ≤ _ := h1

end

end DirichletWeylBound.POS
