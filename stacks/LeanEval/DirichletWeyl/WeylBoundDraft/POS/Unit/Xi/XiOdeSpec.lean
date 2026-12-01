module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.XiOde
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.GreenFdoU

set_option maxSynthPendingDepth 3

/-!
# `xi_ode`, step 1: each component of `projectU θ*F` has `u`-Fourier coefficients solving the Whittaker ODE

`shintaniVecU_smul`, `shintaniVecU_eigen` (`weightedDelta (1/2) (θ*F)_r = (λ/4) (θ*F)_r`) and
`uCoeff_ode`: for a component `r` with `T`-phase `e(μ)`, `v ↦ uCoeff μ (θ*F)_r v` is `C²` and solves the ODE.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open DirichletWeylBound.POS DirichletWeylBound.POS.Unit

variable {q : ℕ} [NeZero q]

lemma shintaniVecU_smul (b : Bool) (c : ℂ) (F : ℍ → ℂ) (r : VecIndex q) (τ : ℍ) :
    shintaniVecU (q := q) b (c • F) r τ = starRingEnd ℂ c * shintaniVecU (q := q) b F r τ := by
  unfold shintaniVecU
  rw [shintaniVec_smul]
  have : (fun s => (starRingEnd ℂ c • shintaniVec (q := q) b F) s τ) =
      starRingEnd ℂ c • (fun s => shintaniVec (q := q) b F s τ) := rfl
  rw [this, map_smul]
  rfl

/-- The components of `projectU θ*F` are weight-`1/2` Laplacian eigenfunctions with eigenvalue `λ/4`. -/
theorem shintaniVecU_eigen (lam : ℝ) {F : ℍ → ℂ} (hF : POS.IsRegTest q F)
    (hΔ : CompactQuotientGreen.Delta F = (fun z => (lam : ℂ) * F z)) (r : VecIndex q) (τ : ℍ) :
    TernaryThetaKernelDifferential.weightedDelta (1 / 2) (shintaniVecU (q := q) false F r) τ =
      ((lam : ℂ) / 4) * shintaniVecU (q := q) false F r τ := by
  have h := shintaniVecU_Delta (q := q) false hF r τ
  have hs : (CompactQuotientGreen.Delta F) = (lam : ℂ) • F := by rw [hΔ]; rfl
  rw [hs, shintaniVecU_smul] at h
  have hw : TernaryThetaHalfSummandDifferential.weight false = 1 / 2 := by
    simp [TernaryThetaHalfSummandDifferential.weight]
  rw [hw] at h
  simp only [TernaryThetaHalfSummandDifferential.shift, Bool.false_eq_true, if_false, zero_mul,
    sub_zero, Complex.conj_ofReal] at h
  linear_combination (-1 / 4 : ℂ) * h

/-- The coordinate version `Ψ(u,v) = G(u + iv)`. -/
def coord (G : ℍ → ℂ) : ℝ × ℝ → ℂ := fun p => G (UpperHalfPlane.ofComplex (⟨p.1, p.2⟩ : ℂ))

lemma coord_mk (G : ℍ → ℂ) {u v : ℝ} (hv : 0 < v) :
    coord G (u, v) = G ⟨⟨u, v⟩, hv⟩ := by
  unfold coord
  simp only
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hv]

lemma contDiffOn_coord (b : Bool) {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (r : VecIndex q) :
    ContDiffOn ℝ 2 (coord (shintaniVecU (q := q) b F r)) Sup := by
  have h := liftPlU_contDiffOn (q := q) b hF.1 r
  have hL : ContDiff ℝ 2 (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) :=
    (Complex.equivRealProdCLM.symm.contDiff : ContDiff ℝ 2 _)
  exact h.comp hL.contDiffOn (fun p hp => hp)

/-- The `T`-phase of the component `s(n,j) = firstFamily N n j` is `e(1/n²)`. -/
lemma T_firstFamily (N : ℕ) [NeZero N] {n : ℕ} (hn : n ∣ 4 * N) (j : ZMod (period N))
    (U : Residues (width N) (period N) → ℂ) :
    TernaryThetaAffineSourceSpace.T N U (firstFamily N n j) = e (1 / (n : ℝ) ^ 2) * U (firstFamily N n j) := by
  show TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) _ * _ = _
  rw [TernaryThetaRectangularVectorTranslation.tPhase_formula]
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h; have := NeZero.ne N; simp_all
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hlt : 4 * N / n < 2 * (width N) ^ 2 := by
    have h1 : 4 * N / n ≤ 4 * N := Nat.div_le_self _ _
    have h2 : N ≤ N * N := Nat.le_mul_self N
    have : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    unfold width; nlinarith
  have hrep : (TernaryThetaRectangularCosetArithmetic.representative (width N) (period N)
      (firstFamily N n j)) 0 = ((4 * N / n : ℕ) : ℤ) := by
    simp only [TernaryThetaRectangularCosetArithmetic.representative, firstFamily,
      Matrix.cons_val_zero]
    rw [ZMod.cast_eq_val, ZMod.val_natCast_of_lt hlt]
  have hrep2 : (TernaryThetaRectangularCosetArithmetic.representative (width N) (period N)
      (firstFamily N n j)) 2 = 0 := by
    simp [TernaryThetaRectangularCosetArithmetic.representative, firstFamily]
  have hc : ((4 * N / n : ℕ) : ℝ) = 4 * N / n := by
    rw [Nat.cast_div hn (by exact_mod_cast hnR)]; push_cast; ring
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [hrep, hrep2]
  congr 2
  simp only [Int.cast_natCast, Int.cast_zero, mul_zero, zero_div, add_zero, hc]
  unfold width
  push_cast
  field_simp
  ring

/-- **Step 1 of `xi_ode`.**  For a component `r` of `θ*F` with `T`-phase `e(μ)`, the `μ`-th `u`-Fourier coefficient
is `C²` on `(0,∞)` and solves `−v²a'' + (4π²μ²v² − πμ v) a − (v/2) a' = (λ/4) a`. -/
theorem uCoeff_ode (lam : ℝ) {F : ℍ → ℂ} (hF : POS.IsRegTest q F)
    (hΔ : CompactQuotientGreen.Delta F = (fun z => (lam : ℂ) * F z)) (r : VecIndex q) (μ : ℝ)
    (hμ : ∀ U : VecIndex q → ℂ, TernaryThetaAffineSourceSpace.T (q * q) U r = e μ * U r) :
    ContDiffOn ℝ 2 (uCoeff μ (shintaniVecU (q := q) false F r)) (Ioi 0) ∧
      ∀ v : ℝ, 0 < v →
        -(v : ℂ) ^ 2 * deriv (deriv (uCoeff μ (shintaniVecU (q := q) false F r))) v +
          (4 * Real.pi ^ 2 * μ ^ 2 * (v : ℂ) ^ 2 - Real.pi * μ * v) *
            uCoeff μ (shintaniVecU (q := q) false F r) v -
          (v : ℂ) / 2 * deriv (uCoeff μ (shintaniVecU (q := q) false F r)) v -
          ((lam : ℂ) / 4) * uCoeff μ (shintaniVecU (q := q) false F r) v = 0 := by
  set G := shintaniVecU (q := q) false F r with hG
  have hmain := fourier_coeff_ode (Ψ := coord G) (μ := μ) (c := (lam : ℂ) / 4)
    (contDiffOn_coord false hF r) ?_ ?_
  · have hu : uCoeff μ G = fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * coord G (u, v) := by
      funext v
      unfold uCoeff coord
      rfl
    rw [hu]
    exact hmain
  · intro u v hv
    rw [coord_mk G (u := u + 1) hv, coord_mk G (u := u) hv]
    have h1 := shintaniVecU_T (q := q) false F r ⟨⟨u, v⟩, hv⟩
    have e1 : (⟨⟨u + 1, v⟩, hv⟩ : ℍ) = TernaryThetaCosetTranslation.translate ⟨⟨u, v⟩, hv⟩ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [TernaryThetaCosetTranslation.translate]
    rw [e1, hG, h1, hμ]
  · intro u v hv
    rw [coord_mk G hv]
    have := shintaniVecU_eigen lam hF hΔ r ⟨⟨u, v⟩, hv⟩
    exact this

end DirichletWeylBound.POS.Unit.Xi
