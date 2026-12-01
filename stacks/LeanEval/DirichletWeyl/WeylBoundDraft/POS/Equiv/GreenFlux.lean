module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSummandDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.FdoStokes

set_option maxSynthPendingDepth 3

/-!
# The Green flux of the weight-`k` hyperbolic Laplacian and its modular invariance

For vector valued `A B : R → ℂ → ℂ` (functions on the plane, only the upper half plane matters) and a real
weight `k`, the real 1-form (flux) `ω_{A,B}` on the upper half plane,
`ω_z(h) = y^k Σ_r [ conj(B_r) dA_r(i h) - A_r conj(dB_r(i h)) + (i k / y) A_r conj(B_r) Im h ]`  (`y = Im z`),
satisfies `d ω = y^k Σ_r (Δ_k A_r conj B_r - A_r conj(Δ_k B_r)) dμ`.  When `A, B` obey a unitary `T`-law and a
unitary `S`-law with a holomorphic multiplier `s`, `s' = (k/z) s`, `|s|² = |z|^{2k}`, `ω` is invariant under
`z ↦ z + 1` and `z ↦ -1/z`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.GreenFlux
open Complex

variable {R : Type*} [Fintype R]

/-- The Green flux 1-form. -/
def omega (k : ℝ) (A B : R → ℂ → ℂ) (z h : ℂ) : ℂ :=
  ((z.im ^ k : ℝ) : ℂ) * ∑ r, (starRingEnd ℂ (B r z) * fderiv ℝ (A r) z (I * h) -
    A r z * starRingEnd ℂ (fderiv ℝ (B r) z (I * h)) +
    (I * (k : ℂ) / (z.im : ℂ)) * A r z * starRingEnd ℂ (B r z) * (h.im : ℂ))

/-- Unitarity of a matrix on the Hermitian pairing. -/
def IsUnitaryMat (M : R → R → ℂ) : Prop :=
  ∀ f g : R → ℂ, ∑ r, (∑ s, M r s * f s) * starRingEnd ℂ (∑ s, M r s * g s) =
    ∑ r, f r * starRingEnd ℂ (g r)

lemma hasFDerivAt_matrix (M : R → R → ℂ) (A : R → ℂ → ℂ) {y : ℂ}
    (hA : ∀ r, DifferentiableAt ℝ (A r) y) (r : R) :
    HasFDerivAt (fun x => ∑ s, M r s * A s x)
      (∑ s, M r s • fderiv ℝ (A s) y) y := by
  have : ∀ s ∈ Finset.univ, HasFDerivAt (fun x => M r s • A s x) (M r s • fderiv ℝ (A s) y) y :=
    fun s _ => ((hA s).hasFDerivAt).const_smul (M r s)
  simpa using HasFDerivAt.fun_sum this

/-- `T`-invariance of the flux. -/
theorem omega_translate (k : ℝ) (A B : R → ℂ → ℂ) (M : R → R → ℂ) (hM : IsUnitaryMat M)
    (hAd : ∀ y : ℂ, 0 < y.im → ∀ r, DifferentiableAt ℝ (A r) y)
    (hBd : ∀ y : ℂ, 0 < y.im → ∀ r, DifferentiableAt ℝ (B r) y)
    (hA : ∀ y : ℂ, 0 < y.im → ∀ r, A r (y + 1) = ∑ s, M r s * A s y)
    (hB : ∀ y : ℂ, 0 < y.im → ∀ r, B r (y + 1) = ∑ s, M r s * B s y)
    (z : ℂ) (hz : 0 < z.im) (h : ℂ) :
    omega k A B (z + 1) h = omega k A B z h := by
  have hz1 : 0 < (z + 1).im := by simpa using hz
  have dA : ∀ r (h' : ℂ), fderiv ℝ (A r) (z + 1) h' = ∑ s, M r s * fderiv ℝ (A s) z h' := by
    intro r h'
    have h1 : HasFDerivAt (fun x => A r (x + 1)) (fderiv ℝ (A r) (z + 1)) z := by
      have := (hAd _ hz1 r).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const (1 : ℂ))
      exact this
    have h2 := hasFDerivAt_matrix M A (fun r => hAd z hz r) r
    have h3 : (fun x => A r (x + 1)) =ᶠ[nhds z] fun x => ∑ s, M r s * A s x := by
      filter_upwards [(Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hz] with y hy
      exact hA y hy r
    have := h1.unique (h2.congr_of_eventuallyEq h3)
    rw [this]; simp
  have dB : ∀ r (h' : ℂ), fderiv ℝ (B r) (z + 1) h' = ∑ s, M r s * fderiv ℝ (B s) z h' := by
    intro r h'
    have h1 : HasFDerivAt (fun x => B r (x + 1)) (fderiv ℝ (B r) (z + 1)) z := by
      have := (hBd _ hz1 r).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const (1 : ℂ))
      exact this
    have h2 := hasFDerivAt_matrix M B (fun r => hBd z hz r) r
    have h3 : (fun x => B r (x + 1)) =ᶠ[nhds z] fun x => ∑ s, M r s * B s x := by
      filter_upwards [(Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hz] with y hy
      exact hB y hy r
    have := h1.unique (h2.congr_of_eventuallyEq h3)
    rw [this]; simp
  unfold omega
  have him : (z + 1).im = z.im := by simp
  simp only [him, hA z hz, hB z hz, dA, dB]
  congr 1
  have e1 := hM (fun s => fderiv ℝ (A s) z (I * h)) (fun s => B s z)
  have e2 := hM (fun s => A s z) (fun s => fderiv ℝ (B s) z (I * h))
  have e3 := hM (fun s => A s z) (fun s => B s z)
  set c : ℂ := I * (k : ℂ) / (z.im : ℂ)
  have t3 : ∀ (a b : R → ℂ), ∑ r, c * a r * b r * (h.im : ℂ) = c * (h.im : ℂ) * ∑ r, a r * b r := by
    intro a b; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    t3, t3]
  simp only [mul_comm (starRingEnd ℂ _)] at *
  rw [e1, e2, e3]

lemma im_neg_inv_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-z⁻¹).im := by
  rw [Complex.neg_im, Complex.inv_im]
  have : 0 < Complex.normSq z := Complex.normSq_pos.mpr (fun h => by simp [h] at hz)
  have h2 : 0 < z.im / Complex.normSq z := by positivity
  linarith [show -(-z.im / Complex.normSq z) = z.im / Complex.normSq z by ring]

/-- Differentiating the `S`-law. -/
lemma fderiv_inverted (F : R → ℂ → ℂ) (M : R → R → ℂ) (s : ℂ → ℂ) (k : ℝ)
    (hs : ∀ y : ℂ, 0 < y.im → HasDerivAt s (k / y * s y) y)
    (hFd : ∀ y : ℂ, 0 < y.im → ∀ r, DifferentiableAt ℝ (F r) y)
    (hF : ∀ y : ℂ, 0 < y.im → ∀ r, F r (-y⁻¹) = s y * ∑ t, M r t * F t y)
    (z : ℂ) (hz : 0 < z.im) (r : R) (h' : ℂ) :
    fderiv ℝ (F r) (-z⁻¹) (h' / z ^ 2) = k / z * s z * h' * (∑ t, M r t * F t z) +
      s z * ∑ t, M r t * fderiv ℝ (F t) z h' := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hS : HasDerivAt (fun x : ℂ => -x⁻¹) (z ^ 2)⁻¹ z := by
    exact HasDerivAt.congr_deriv (HasDerivAt.neg (hasDerivAt_inv hz0)) (by simp)
  have hSf := hS.hasFDerivAt.restrictScalars ℝ
  have h1 := (hFd _ (im_neg_inv_pos hz) r).hasFDerivAt.comp z hSf
  have h2 := HasFDerivAt.mul ((hs z hz).hasFDerivAt.restrictScalars ℝ) (hasFDerivAt_matrix M F (fun r => hFd z hz r) r)
  have h3 : (F r ∘ fun x : ℂ => -x⁻¹) =ᶠ[nhds z] fun x => s x * ∑ t, M r t * F t x := by
    filter_upwards [(Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hz] with y hy
    exact hF y hy r
  have := h1.unique (h2.congr_of_eventuallyEq h3)
  have := congrArg (fun L => L h') this
  simp at this
  rw [div_eq_mul_inv, this]; ring

lemma coeff_identity (k : ℝ) {z : ℂ} (hz : 0 < z.im) (h : ℂ) :
    (k : ℂ) / z * (I * h) - starRingEnd ℂ ((k : ℂ) / z * (I * h)) +
      (I * (k : ℂ) / (((-z⁻¹).im : ℝ) : ℂ)) * ((h / z ^ 2).im : ℂ) = I * (k : ℂ) / (z.im : ℂ) * (h.im : ℂ) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hn0 : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  have hn : Complex.normSq z ≠ 0 := hn0.ne'
  have hv : z.im ≠ 0 := hz.ne'
  have him : (-z⁻¹).im = z.im / Complex.normSq z := by
    rw [Complex.neg_im, Complex.inv_im]; ring
  have e : h / z ^ 2 = (h * starRingEnd ℂ z ^ 2) / (((Complex.normSq z) ^ 2 : ℝ) : ℂ) := by
    have : (z * starRingEnd ℂ z) = (Complex.normSq z : ℂ) := Complex.mul_conj z
    have hzc : (starRingEnd ℂ z) ≠ 0 := by simpa using hz0
    push_cast
    rw [← this]
    field_simp
  have eim : (h / z ^ 2).im = (h * starRingEnd ℂ z ^ 2).im / (Complex.normSq z) ^ 2 := by
    rw [e, Complex.div_ofReal_im]
  rw [him, eim]
  have hn' : z.re * z.re + z.im * z.im ≠ 0 := by rwa [Complex.normSq_apply] at hn
  apply Complex.ext
  · simp [Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_two, Complex.mul_re, Complex.mul_im]
    field_simp
    ring
  · simp [Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_two, Complex.mul_re, Complex.mul_im]
    field_simp
    ring

/-- `S`-invariance of the flux: `ω_{-1/z}(h / z²) = ω_z(h)`. -/
theorem omega_inverted (k : ℝ) (A B : R → ℂ → ℂ) (M : R → R → ℂ) (hM : IsUnitaryMat M) (s : ℂ → ℂ)
    (hs : ∀ y : ℂ, 0 < y.im → HasDerivAt s (k / y * s y) y)
    (hAd : ∀ y : ℂ, 0 < y.im → ∀ r, DifferentiableAt ℝ (A r) y)
    (hBd : ∀ y : ℂ, 0 < y.im → ∀ r, DifferentiableAt ℝ (B r) y)
    (hA : ∀ y : ℂ, 0 < y.im → ∀ r, A r (-y⁻¹) = s y * ∑ t, M r t * A t y)
    (hB : ∀ y : ℂ, 0 < y.im → ∀ r, B r (-y⁻¹) = s y * ∑ t, M r t * B t y)
    (hw : ∀ y : ℂ, 0 < y.im → (-y⁻¹).im ^ k * ‖s y‖ ^ 2 = y.im ^ k)
    (z : ℂ) (hz : 0 < z.im) (h : ℂ) :
    omega k A B (-z⁻¹) (h / z ^ 2) = omega k A B z h := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hW := im_neg_inv_pos hz
  have dA : ∀ r, fderiv ℝ (A r) (-z⁻¹) (I * (h / z ^ 2)) = (k : ℂ) / z * s z * (I * h) * (∑ t, M r t * A t z) +
      s z * ∑ t, M r t * fderiv ℝ (A t) z (I * h) := fun r => by
    rw [show I * (h / z ^ 2) = (I * h) / z ^ 2 by ring]; exact fderiv_inverted A M s k hs hAd hA z hz r (I * h)
  have dB : ∀ r, fderiv ℝ (B r) (-z⁻¹) (I * (h / z ^ 2)) = (k : ℂ) / z * s z * (I * h) * (∑ t, M r t * B t z) +
      s z * ∑ t, M r t * fderiv ℝ (B t) z (I * h) := fun r => by
    rw [show I * (h / z ^ 2) = (I * h) / z ^ 2 by ring]; exact fderiv_inverted B M s k hs hBd hB z hz r (I * h)
  have u1 := hM (fun t => A t z) (fun t => B t z)
  have u2 := hM (fun t => fderiv ℝ (A t) z (I * h)) (fun t => B t z)
  have u3 := hM (fun t => A t z) (fun t => fderiv ℝ (B t) z (I * h))
  set C : ℂ := (k : ℂ) / z * (I * h) - starRingEnd ℂ ((k : ℂ) / z * (I * h)) +
      (I * (k : ℂ) / (((-z⁻¹).im : ℝ) : ℂ)) * ((h / z ^ 2).im : ℂ) with hC
  have hsum : ∀ r, starRingEnd ℂ (B r (-z⁻¹)) * fderiv ℝ (A r) (-z⁻¹) (I * (h / z ^ 2)) -
      A r (-z⁻¹) * starRingEnd ℂ (fderiv ℝ (B r) (-z⁻¹) (I * (h / z ^ 2))) +
      (I * (k : ℂ) / (((-z⁻¹).im : ℝ) : ℂ)) * A r (-z⁻¹) * starRingEnd ℂ (B r (-z⁻¹)) * (((h / z ^ 2).im : ℝ) : ℂ) =
      (s z * starRingEnd ℂ (s z)) * (C * ((∑ t, M r t * A t z) * starRingEnd ℂ (∑ t, M r t * B t z)) +
        (∑ t, M r t * fderiv ℝ (A t) z (I * h)) * starRingEnd ℂ (∑ t, M r t * B t z) -
        (∑ t, M r t * A t z) * starRingEnd ℂ (∑ t, M r t * fderiv ℝ (B t) z (I * h))) := by
    intro r
    rw [dA, dB, hA z hz, hB z hz, hC]
    simp only [map_mul, map_add, map_sub, map_div₀, Complex.conj_ofReal, Complex.conj_I]
    ring
  unfold omega
  simp only [hsum]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [u1, u2, u3]
  have hnorm : s z * starRingEnd ℂ (s z) = ((‖s z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcoef := coeff_identity k hz h
  rw [hnorm, show C = I * (k : ℂ) / (z.im : ℂ) * (h.im : ℂ) from hcoef]
  have hwC : (((-z⁻¹).im ^ k : ℝ) : ℂ) * ((‖s z‖ ^ 2 : ℝ) : ℂ) = ((z.im ^ k : ℝ) : ℂ) := by
    exact_mod_cast hw z hz
  rw [← mul_assoc, hwC]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have t : ∑ r, I * (k : ℂ) / (z.im : ℂ) * A r z * starRingEnd ℂ (B r z) * (h.im : ℂ) =
      I * (k : ℂ) / (z.im : ℂ) * (h.im : ℂ) * ∑ r, A r z * starRingEnd ℂ (B r z) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  have t2 : ∑ r, starRingEnd ℂ (B r z) * fderiv ℝ (A r) z (I * h) =
      ∑ r, fderiv ℝ (A r) z (I * h) * starRingEnd ℂ (B r z) := Finset.sum_congr rfl fun r _ => mul_comm _ _
  rw [t, t2]; ring

/-! ### The divergence identity -/

lemma hasDerivAt_horiz (F : ℂ → ℂ) (c : ℂ) (x : ℝ) (hF : DifferentiableAt ℝ F ((x : ℂ) + c)) :
    HasDerivAt (fun t : ℝ => F ((t : ℂ) + c)) (fderiv ℝ F ((x : ℂ) + c) 1) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + c) 1 x :=
    (HasDerivAt.ofReal_comp (hasDerivAt_id x)).add_const c
  exact hF.hasFDerivAt.comp_hasDerivAt x h1

lemma hasDerivAt_vert (F : ℂ → ℂ) (c : ℂ) (x : ℝ) (hF : DifferentiableAt ℝ F (c + (x : ℂ) * I)) :
    HasDerivAt (fun t : ℝ => F (c + (t : ℂ) * I)) (fderiv ℝ F (c + (x : ℂ) * I) I) x := by
  have h1 : HasDerivAt (fun t : ℝ => c + (t : ℂ) * I) I x := by
    have := ((HasDerivAt.ofReal_comp (hasDerivAt_id x)).mul_const I).const_add c
    simpa using this
  exact hF.hasFDerivAt.comp_hasDerivAt x h1

lemma hasDerivAt_deriv_of_cd2 {f : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have : DifferentiableAt ℝ (deriv f) x := by
    have e : deriv f = fun t => fderiv ℝ f t 1 := funext fun t => (fderiv_apply_one_eq_deriv).symm
    rw [e]; exact (h1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  exact this.hasDerivAt

/-- One dimensional Green identity (derivative of the flux along a line). -/
lemma hasDerivAt_line (f g : R → ℝ → ℂ) (x : ℝ) (c : ℂ) (hf : ∀ r, ContDiffAt ℝ 2 (f r) x)
    (hg : ∀ r, ContDiffAt ℝ 2 (g r) x) :
    HasDerivAt (fun t => ∑ r, (-deriv (f r) t * starRingEnd ℂ (g r t) +
        f r t * starRingEnd ℂ (deriv (g r) t) + c * f r t * starRingEnd ℂ (g r t)))
      (∑ r, (-deriv (deriv (f r)) x * starRingEnd ℂ (g r x) +
        f r x * starRingEnd ℂ (deriv (deriv (g r)) x) +
        c * (deriv (f r) x * starRingEnd ℂ (g r x) + f r x * starRingEnd ℂ (deriv (g r) x)))) x := by
  have key : ∀ r ∈ Finset.univ, HasDerivAt (fun t => (-deriv (f r) t * starRingEnd ℂ (g r t) +
        f r t * starRingEnd ℂ (deriv (g r) t) + c * f r t * starRingEnd ℂ (g r t)))
      (-deriv (deriv (f r)) x * starRingEnd ℂ (g r x) +
        f r x * starRingEnd ℂ (deriv (deriv (g r)) x) +
        c * (deriv (f r) x * starRingEnd ℂ (g r x) + f r x * starRingEnd ℂ (deriv (g r) x))) x := by
    intro r _
    have f1 : HasDerivAt (f r) (deriv (f r) x) x := ((hf r).differentiableAt (by norm_num)).hasDerivAt
    have g1 : HasDerivAt (g r) (deriv (g r) x) x := ((hg r).differentiableAt (by norm_num)).hasDerivAt
    have f2 := hasDerivAt_deriv_of_cd2 (hf r)
    have g2 := hasDerivAt_deriv_of_cd2 (hg r)
    have g1s : HasDerivAt (fun t => starRingEnd ℂ (g r t)) (starRingEnd ℂ (deriv (g r) x)) x :=
      HasDerivAt.star g1
    have g2s : HasDerivAt (fun t => starRingEnd ℂ (deriv (g r) t)) (starRingEnd ℂ (deriv (deriv (g r)) x)) x :=
      HasDerivAt.star g2
    have := HasDerivAt.add (HasDerivAt.add (HasDerivAt.mul (HasDerivAt.neg f2) g1s)
      (HasDerivAt.mul f1 g2s)) (HasDerivAt.mul (HasDerivAt.const_mul c f1) g1s)
    refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq this
      (Filter.Eventually.of_forall fun t => ?_)) ?_
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]; try ring
    · simp only [Pi.neg_apply]; try ring
  have := HasDerivAt.fun_sum key
  exact this

/-- The `u`-component of the flux. -/
def Ju (k : ℝ) (A B : R → ℂ → ℂ) (u v : ℝ) : ℂ := omega k A B ⟨u, v⟩ I

/-- The `v`-component of the flux. -/
def Jv (k : ℝ) (A B : R → ℂ → ℂ) (u v : ℝ) : ℂ := - omega k A B ⟨u, v⟩ 1

lemma mk_eq_add' (u v : ℝ) : (⟨u, v⟩ : ℂ) = (u : ℂ) + (v : ℂ) * I := by
  apply Complex.ext <;> simp

lemma mk_eq_add (u v : ℝ) : (⟨u, v⟩ : ℂ) = (u : ℂ) + (v : ℂ) * I := by
  apply Complex.ext <;> simp

lemma Ju_eq (k : ℝ) (A B : R → ℂ → ℂ) (hAd : ∀ y : ℂ, 0 < y.im → ∀ r, DifferentiableAt ℝ (A r) y)
    (hBd : ∀ y : ℂ, 0 < y.im → ∀ r, DifferentiableAt ℝ (B r) y) (t v : ℝ) (hv : 0 < v) :
    Ju k A B t v = ((v ^ k : ℝ) : ℂ) * ∑ r, (-deriv (fun s : ℝ => A r ⟨s, v⟩) t *
        starRingEnd ℂ (B r ⟨t, v⟩) + A r ⟨t, v⟩ * starRingEnd ℂ (deriv (fun s : ℝ => B r ⟨s, v⟩) t) +
        (I * (k : ℂ) / (v : ℂ)) * A r ⟨t, v⟩ * starRingEnd ℂ (B r ⟨t, v⟩)) := by
  have hz : 0 < (⟨t, v⟩ : ℂ).im := hv
  unfold Ju omega
  simp only [Complex.I_im, ofReal_one, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 := hasDerivAt_horiz (A r) ((v : ℂ) * I) t (by rw [← mk_eq_add]; exact hAd _ hz r)
  have h2 := hasDerivAt_horiz (B r) ((v : ℂ) * I) t (by rw [← mk_eq_add]; exact hBd _ hz r)
  simp only [← mk_eq_add] at h1 h2
  rw [h1.deriv, h2.deriv, show I * I = -1 by simp, ContinuousLinearMap.map_neg,
    ContinuousLinearMap.map_neg, map_neg]
  ring

lemma Jv_eq (k : ℝ) (A B : R → ℂ → ℂ) (hAd : ∀ y : ℂ, 0 < y.im → ∀ r, DifferentiableAt ℝ (A r) y)
    (hBd : ∀ y : ℂ, 0 < y.im → ∀ r, DifferentiableAt ℝ (B r) y) (u t : ℝ) (ht : 0 < t) :
    Jv k A B u t = ((t ^ k : ℝ) : ℂ) * ∑ r, (-deriv (fun s : ℝ => A r ⟨u, s⟩) t *
        starRingEnd ℂ (B r ⟨u, t⟩) + A r ⟨u, t⟩ * starRingEnd ℂ (deriv (fun s : ℝ => B r ⟨u, s⟩) t)) := by
  have hz : 0 < (⟨u, t⟩ : ℂ).im := ht
  unfold Jv omega
  simp only [Complex.one_im, ofReal_zero, mul_zero, add_zero, mul_one]
  rw [← mul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 := hasDerivAt_vert (A r) (u : ℂ) t (by rw [← mk_eq_add']; exact hAd _ hz r)
  have h2 := hasDerivAt_vert (B r) (u : ℂ) t (by rw [← mk_eq_add']; exact hBd _ hz r)
  simp only [← mk_eq_add'] at h1 h2
  rw [h1.deriv, h2.deriv]
  ring

/-- The derivative of `J_u` in `u` (in terms of iterated line derivatives). -/
def dJuLine (k : ℝ) (A B : R → ℂ → ℂ) (u v : ℝ) : ℂ := ((v ^ k : ℝ) : ℂ) * ∑ r,
  (-deriv (deriv fun s : ℝ => A r ⟨s, v⟩) u * starRingEnd ℂ (B r ⟨u, v⟩) +
    A r ⟨u, v⟩ * starRingEnd ℂ (deriv (deriv fun s : ℝ => B r ⟨s, v⟩) u) +
    (I * (k : ℂ) / (v : ℂ)) * (deriv (fun s : ℝ => A r ⟨s, v⟩) u * starRingEnd ℂ (B r ⟨u, v⟩) +
      A r ⟨u, v⟩ * starRingEnd ℂ (deriv (fun s : ℝ => B r ⟨s, v⟩) u)))

/-- The derivative of `J_v` in `v` (in terms of iterated line derivatives). -/
def dJvLine (k : ℝ) (A B : R → ℂ → ℂ) (u v : ℝ) : ℂ :=
  ((k * v ^ (k - 1) : ℝ) : ℂ) * ∑ r, (-deriv (fun s : ℝ => A r ⟨u, s⟩) v * starRingEnd ℂ (B r ⟨u, v⟩) +
      A r ⟨u, v⟩ * starRingEnd ℂ (deriv (fun s : ℝ => B r ⟨u, s⟩) v)) +
  ((v ^ k : ℝ) : ℂ) * ∑ r, (-deriv (deriv fun s : ℝ => A r ⟨u, s⟩) v * starRingEnd ℂ (B r ⟨u, v⟩) +
      A r ⟨u, v⟩ * starRingEnd ℂ (deriv (deriv fun s : ℝ => B r ⟨u, s⟩) v))

lemma hasDerivAt_JuJv (k : ℝ) (A B : R → ℂ → ℂ)
    (hA : ∀ r, ContDiffOn ℝ 2 (A r) {z : ℂ | 0 < z.im})
    (hB : ∀ r, ContDiffOn ℝ 2 (B r) {z : ℂ | 0 < z.im}) (u v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun t => Ju k A B t v) (dJuLine k A B u v) u ∧
    HasDerivAt (fun t => Jv k A B u t) (dJvLine k A B u v) v := by
  have hup : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hAc : ∀ r y, 0 < y.im → ContDiffAt ℝ 2 (A r) y := fun r y hy => (hA r).contDiffAt (hup.mem_nhds hy)
  have hBc : ∀ r y, 0 < y.im → ContDiffAt ℝ 2 (B r) y := fun r y hy => (hB r).contDiffAt (hup.mem_nhds hy)
  have hAd : ∀ y : ℂ, 0 < y.im → ∀ r, DifferentiableAt ℝ (A r) y :=
    fun y hy r => (hAc r y hy).differentiableAt (by norm_num)
  have hBd : ∀ y : ℂ, 0 < y.im → ∀ r, DifferentiableAt ℝ (B r) y :=
    fun y hy r => (hBc r y hy).differentiableAt (by norm_num)
  have hz : 0 < (⟨u, v⟩ : ℂ).im := hv
  have hofr : ContDiff ℝ 2 (fun s : ℝ => (s : ℂ)) := Complex.ofRealCLM.contDiff
  -- horizontal line
  have hfu : ∀ r, ContDiffAt ℝ 2 (fun s : ℝ => A r ⟨s, v⟩) u := fun r => by
    have : ContDiffAt ℝ 2 (fun s : ℝ => ((s : ℂ) + (v : ℂ) * I)) u := (hofr.add contDiff_const).contDiffAt
    have h := (hAc r _ (by simpa using hv : 0 < ((u : ℂ) + (v : ℂ) * I).im)).comp u this
    simpa [Function.comp_def, mk_eq_add] using h
  have hgu : ∀ r, ContDiffAt ℝ 2 (fun s : ℝ => B r ⟨s, v⟩) u := fun r => by
    have : ContDiffAt ℝ 2 (fun s : ℝ => ((s : ℂ) + (v : ℂ) * I)) u := (hofr.add contDiff_const).contDiffAt
    have h := (hBc r _ (by simpa using hv : 0 < ((u : ℂ) + (v : ℂ) * I).im)).comp u this
    simpa [Function.comp_def, mk_eq_add] using h
  have hfv : ∀ r, ContDiffAt ℝ 2 (fun s : ℝ => A r ⟨u, s⟩) v := fun r => by
    have : ContDiffAt ℝ 2 (fun s : ℝ => ((u : ℂ) + (s : ℂ) * I)) v := (contDiff_const.add (hofr.mul contDiff_const)).contDiffAt
    have h := (hAc r _ (by simpa using hv : 0 < ((u : ℂ) + (v : ℂ) * I).im)).comp v this
    simpa [Function.comp_def, mk_eq_add] using h
  have hgv : ∀ r, ContDiffAt ℝ 2 (fun s : ℝ => B r ⟨u, s⟩) v := fun r => by
    have : ContDiffAt ℝ 2 (fun s : ℝ => ((u : ℂ) + (s : ℂ) * I)) v := (contDiff_const.add (hofr.mul contDiff_const)).contDiffAt
    have h := (hBc r _ (by simpa using hv : 0 < ((u : ℂ) + (v : ℂ) * I).im)).comp v this
    simpa [Function.comp_def, mk_eq_add] using h
  have hu := hasDerivAt_line (fun r s => A r ⟨s, v⟩) (fun r s => B r ⟨s, v⟩) u (I * (k : ℂ) / (v : ℂ)) hfu hgu
  have hv' := hasDerivAt_line (fun r s => A r ⟨u, s⟩) (fun r s => B r ⟨u, s⟩) v 0 hfv hgv
  have eu : (fun t => Ju k A B t v) = fun t => ((v ^ k : ℝ) : ℂ) * ∑ r, (-deriv (fun s : ℝ => A r ⟨s, v⟩) t *
        starRingEnd ℂ (B r ⟨t, v⟩) + A r ⟨t, v⟩ * starRingEnd ℂ (deriv (fun s : ℝ => B r ⟨s, v⟩) t) +
        (I * (k : ℂ) / (v : ℂ)) * A r ⟨t, v⟩ * starRingEnd ℂ (B r ⟨t, v⟩)) :=
    funext fun t => Ju_eq k A B hAd hBd t v hv
  have hpow : HasDerivAt (fun t : ℝ => ((t ^ k : ℝ) : ℂ)) ((k * v ^ (k - 1) : ℝ) : ℂ) v :=
    (Real.hasDerivAt_rpow_const (Or.inl hv.ne')).ofReal_comp
  have ev : (fun t => Jv k A B u t) =ᶠ[nhds v] fun t => ((t ^ k : ℝ) : ℂ) * ∑ r, (-deriv (fun s : ℝ => A r ⟨u, s⟩) t *
        starRingEnd ℂ (B r ⟨u, t⟩) + A r ⟨u, t⟩ * starRingEnd ℂ (deriv (fun s : ℝ => B r ⟨u, s⟩) t) +
        (0 : ℂ) * A r ⟨u, t⟩ * starRingEnd ℂ (B r ⟨u, t⟩)) := by
    filter_upwards [Ioi_mem_nhds hv] with t ht
    rw [Jv_eq k A B hAd hBd u t ht]
    simp
  have h1 := HasDerivAt.congr_of_eventuallyEq (HasDerivAt.const_mul (((v ^ k : ℝ)) : ℂ) hu)
    (Filter.Eventually.of_forall fun t => congrFun eu t)
  have h2 := HasDerivAt.congr_of_eventuallyEq (HasDerivAt.mul hpow hv') ev
  refine ⟨HasDerivAt.congr_deriv h1 ?_, HasDerivAt.congr_deriv h2 ?_⟩
  · unfold dJuLine; rfl
  · unfold dJvLine; simp

/-- **Divergence identity.**  For `C²` functions on the upper half plane,
`∂ᵤ J_u + ∂ᵥ J_v = (v^k / v²) Σ_r (Δ_k A_r · conj B_r - A_r · conj (Δ_k B_r))`. -/
theorem div_identity (k : ℝ) (A B : R → ℂ → ℂ)
    (hA : ∀ r, ContDiffOn ℝ 2 (A r) {z : ℂ | 0 < z.im})
    (hB : ∀ r, ContDiffOn ℝ 2 (B r) {z : ℂ | 0 < z.im}) (u v : ℝ) (hv : 0 < v) :
    deriv (fun t => Ju k A B t v) u + deriv (fun t => Jv k A B u t) v =
      ((v ^ k / v ^ 2 : ℝ) : ℂ) * ∑ r,
        (TernaryThetaSummandDifferential.weightLap k (fun a b => A r ⟨a, b⟩) u v * starRingEnd ℂ (B r ⟨u, v⟩) -
          A r ⟨u, v⟩ * starRingEnd ℂ
            (TernaryThetaSummandDifferential.weightLap k (fun a b => B r ⟨a, b⟩) u v)) := by
  have hup : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hAc : ∀ r y, 0 < y.im → ContDiffAt ℝ 2 (A r) y := fun r y hy => (hA r).contDiffAt (hup.mem_nhds hy)
  have hBc : ∀ r y, 0 < y.im → ContDiffAt ℝ 2 (B r) y := fun r y hy => (hB r).contDiffAt (hup.mem_nhds hy)
  have hAd : ∀ y : ℂ, 0 < y.im → ∀ r, DifferentiableAt ℝ (A r) y :=
    fun y hy r => (hAc r y hy).differentiableAt (by norm_num)
  have hBd : ∀ y : ℂ, 0 < y.im → ∀ r, DifferentiableAt ℝ (B r) y :=
    fun y hy r => (hBc r y hy).differentiableAt (by norm_num)
  have hz : 0 < (⟨u, v⟩ : ℂ).im := hv
  have hofr : ContDiff ℝ 2 (fun s : ℝ => (s : ℂ)) := Complex.ofRealCLM.contDiff
  -- horizontal line
  have hfu : ∀ r, ContDiffAt ℝ 2 (fun s : ℝ => A r ⟨s, v⟩) u := fun r => by
    have : ContDiffAt ℝ 2 (fun s : ℝ => ((s : ℂ) + (v : ℂ) * I)) u := (hofr.add contDiff_const).contDiffAt
    have h := (hAc r _ (by simpa using hv : 0 < ((u : ℂ) + (v : ℂ) * I).im)).comp u this
    simpa [Function.comp_def, mk_eq_add] using h
  have hgu : ∀ r, ContDiffAt ℝ 2 (fun s : ℝ => B r ⟨s, v⟩) u := fun r => by
    have : ContDiffAt ℝ 2 (fun s : ℝ => ((s : ℂ) + (v : ℂ) * I)) u := (hofr.add contDiff_const).contDiffAt
    have h := (hBc r _ (by simpa using hv : 0 < ((u : ℂ) + (v : ℂ) * I).im)).comp u this
    simpa [Function.comp_def, mk_eq_add] using h
  have hfv : ∀ r, ContDiffAt ℝ 2 (fun s : ℝ => A r ⟨u, s⟩) v := fun r => by
    have : ContDiffAt ℝ 2 (fun s : ℝ => ((u : ℂ) + (s : ℂ) * I)) v := (contDiff_const.add (hofr.mul contDiff_const)).contDiffAt
    have h := (hAc r _ (by simpa using hv : 0 < ((u : ℂ) + (v : ℂ) * I).im)).comp v this
    simpa [Function.comp_def, mk_eq_add] using h
  have hgv : ∀ r, ContDiffAt ℝ 2 (fun s : ℝ => B r ⟨u, s⟩) v := fun r => by
    have : ContDiffAt ℝ 2 (fun s : ℝ => ((u : ℂ) + (s : ℂ) * I)) v := (contDiff_const.add (hofr.mul contDiff_const)).contDiffAt
    have h := (hBc r _ (by simpa using hv : 0 < ((u : ℂ) + (v : ℂ) * I).im)).comp v this
    simpa [Function.comp_def, mk_eq_add] using h
  have hu := hasDerivAt_line (fun r s => A r ⟨s, v⟩) (fun r s => B r ⟨s, v⟩) u (I * (k : ℂ) / (v : ℂ)) hfu hgu
  have hv' := hasDerivAt_line (fun r s => A r ⟨u, s⟩) (fun r s => B r ⟨u, s⟩) v 0 hfv hgv
  have eu : (fun t => Ju k A B t v) = fun t => ((v ^ k : ℝ) : ℂ) * ∑ r, (-deriv (fun s : ℝ => A r ⟨s, v⟩) t *
        starRingEnd ℂ (B r ⟨t, v⟩) + A r ⟨t, v⟩ * starRingEnd ℂ (deriv (fun s : ℝ => B r ⟨s, v⟩) t) +
        (I * (k : ℂ) / (v : ℂ)) * A r ⟨t, v⟩ * starRingEnd ℂ (B r ⟨t, v⟩)) :=
    funext fun t => Ju_eq k A B hAd hBd t v hv
  have hpow : HasDerivAt (fun t : ℝ => ((t ^ k : ℝ) : ℂ)) ((k * v ^ (k - 1) : ℝ) : ℂ) v :=
    (Real.hasDerivAt_rpow_const (Or.inl hv.ne')).ofReal_comp
  have ev : (fun t => Jv k A B u t) =ᶠ[nhds v] fun t => ((t ^ k : ℝ) : ℂ) * ∑ r, (-deriv (fun s : ℝ => A r ⟨u, s⟩) t *
        starRingEnd ℂ (B r ⟨u, t⟩) + A r ⟨u, t⟩ * starRingEnd ℂ (deriv (fun s : ℝ => B r ⟨u, s⟩) t) +
        (0 : ℂ) * A r ⟨u, t⟩ * starRingEnd ℂ (B r ⟨u, t⟩)) := by
    filter_upwards [Ioi_mem_nhds hv] with t ht
    rw [Jv_eq k A B hAd hBd u t ht]
    simp
  have h1 := HasDerivAt.congr_of_eventuallyEq (HasDerivAt.const_mul (((v ^ k : ℝ)) : ℂ) hu)
    (Filter.Eventually.of_forall fun t => congrFun eu t)
  have h2 := HasDerivAt.congr_of_eventuallyEq (HasDerivAt.mul hpow hv') ev
  rw [h1.deriv, h2.deriv]
  simp only [TernaryThetaSummandDifferential.weightLap]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hvc : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have e1 : ((k * v ^ (k - 1) : ℝ) : ℂ) = (k : ℂ) * ((v ^ k : ℝ) : ℂ) / (v : ℂ) := by
    rw [Real.rpow_sub_one hv.ne']; push_cast; field_simp
  have e2 : ((v ^ k / v ^ 2 : ℝ) : ℂ) = ((v ^ k : ℝ) : ℂ) / (v : ℂ) ^ 2 := by push_cast; ring
  rw [e1, e2]
  simp only [map_add, map_sub, map_mul, map_neg, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_pow,
    Complex.conj_natCast]
  field_simp
  ring

/-! ### Regularity of the partial derivatives -/

/-- The open upper half plane in `ℂ`. -/
def upper : Set ℂ := {z : ℂ | 0 < z.im}

lemma isOpen_upper : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

/-- The directional first derivative `y ↦ dF_y(e)`. -/
def D1 (F : ℂ → ℂ) (e : ℂ) : ℂ → ℂ := fun y => fderiv ℝ F y e

lemma contDiffOn_D1 {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F upper) (e : ℂ) : ContDiffOn ℝ 1 (D1 F e) upper := by
  have h : ContDiffOn ℝ 1 (fderiv ℝ F) upper := hF.fderiv_of_isOpen isOpen_upper (by norm_num)
  exact h.clm_apply contDiffOn_const

lemma continuousOn_D1 {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F upper) (e : ℂ) : ContinuousOn (D1 F e) upper :=
  (contDiffOn_D1 hF e).continuousOn

lemma continuousOn_D2 {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F upper) (e e' : ℂ) :
    ContinuousOn (D1 (D1 F e) e') upper := by
  have h : ContinuousOn (fderiv ℝ (D1 F e)) upper :=
    (contDiffOn_D1 hF e).continuousOn_fderiv_of_isOpen isOpen_upper le_rfl
  exact h.clm_apply continuousOn_const

lemma differentiableAt_of_cd {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F upper) {y : ℂ} (hy : y ∈ upper) :
    DifferentiableAt ℝ F y :=
  ((hF.contDiffAt (isOpen_upper.mem_nhds hy)).differentiableAt (by norm_num))

lemma differentiableAt_D1 {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F upper) (e : ℂ) {y : ℂ} (hy : y ∈ upper) :
    DifferentiableAt ℝ (D1 F e) y :=
  (((contDiffOn_D1 hF e).contDiffAt (isOpen_upper.mem_nhds hy)).differentiableAt (by norm_num))

lemma deriv_line_h {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F upper) (u v : ℝ) (hv : 0 < v) :
    deriv (fun s : ℝ => F ⟨s, v⟩) u = D1 F 1 ⟨u, v⟩ := by
  have := hasDerivAt_horiz F ((v : ℂ) * I) u (by rw [← mk_eq_add]; exact differentiableAt_of_cd hF hv)
  simp only [← mk_eq_add] at this
  exact this.deriv

lemma deriv_line_v {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F upper) (u v : ℝ) (hv : 0 < v) :
    deriv (fun s : ℝ => F ⟨u, s⟩) v = D1 F I ⟨u, v⟩ := by
  have := hasDerivAt_vert F (u : ℂ) v (by rw [← mk_eq_add]; exact differentiableAt_of_cd hF hv)
  simp only [← mk_eq_add] at this
  exact this.deriv

lemma deriv2_line_h {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F upper) (u v : ℝ) (hv : 0 < v) :
    deriv (deriv fun s : ℝ => F ⟨s, v⟩) u = D1 (D1 F 1) 1 ⟨u, v⟩ := by
  have e : deriv (fun s : ℝ => F ⟨s, v⟩) = fun s : ℝ => D1 F 1 ⟨s, v⟩ :=
    funext fun s => deriv_line_h hF s v hv
  rw [e]
  have := hasDerivAt_horiz (D1 F 1) ((v : ℂ) * I) u (by rw [← mk_eq_add]; exact differentiableAt_D1 hF 1 hv)
  simp only [← mk_eq_add] at this
  exact this.deriv

lemma deriv2_line_v {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F upper) (u v : ℝ) (hv : 0 < v) :
    deriv (deriv fun s : ℝ => F ⟨u, s⟩) v = D1 (D1 F I) I ⟨u, v⟩ := by
  have e : deriv (fun s : ℝ => F ⟨u, s⟩) = fun s : ℝ => if 0 < s then D1 F I ⟨u, s⟩ else deriv (fun s : ℝ => F ⟨u, s⟩) s := by
    funext s
    split_ifs with hs
    · exact deriv_line_v hF u s hs
    · rfl
  have e2 : deriv (fun s : ℝ => F ⟨u, s⟩) =ᶠ[nhds v] fun s : ℝ => D1 F I ⟨u, s⟩ := by
    filter_upwards [Ioi_mem_nhds hv] with s hs
    exact deriv_line_v hF u s hs
  rw [e2.deriv_eq]
  have := hasDerivAt_vert (D1 F I) (u : ℂ) v (by rw [← mk_eq_add]; exact differentiableAt_D1 hF I hv)
  simp only [← mk_eq_add] at this
  exact this.deriv

lemma continuous_mk : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
  simp_rw [mk_eq_add]
  exact (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

lemma contOn_plane {g : ℂ → ℂ} (hg : ContinuousOn g upper) :
    ContinuousOn (fun p : ℝ × ℝ => g ⟨p.1, p.2⟩) {p : ℝ × ℝ | 0 < p.2} := by
  refine hg.comp (f := fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) continuous_mk.continuousOn ?_
  intro p hp
  exact hp

lemma contOn_rpow_plane (c : ℝ) : ContinuousOn (fun p : ℝ × ℝ => ((p.2 ^ c : ℝ) : ℂ)) {p : ℝ × ℝ | 0 < p.2} := by
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  refine ContinuousOn.rpow_const (by fun_prop) fun p hp => Or.inl (ne_of_gt hp)

lemma Ju_eq' (k : ℝ) (A B : R → ℂ → ℂ) (hA : ∀ r, ContDiffOn ℝ 2 (A r) upper)
    (hB : ∀ r, ContDiffOn ℝ 2 (B r) upper) (u v : ℝ) (hv : 0 < v) :
    Ju k A B u v = ((v ^ k : ℝ) : ℂ) * ∑ r, (-D1 (A r) 1 ⟨u, v⟩ * starRingEnd ℂ (B r ⟨u, v⟩) +
      A r ⟨u, v⟩ * starRingEnd ℂ (D1 (B r) 1 ⟨u, v⟩) +
      (I * (k : ℂ) / (v : ℂ)) * A r ⟨u, v⟩ * starRingEnd ℂ (B r ⟨u, v⟩)) := by
  rw [Ju_eq k A B (fun y hy r => differentiableAt_of_cd (hA r) hy) (fun y hy r => differentiableAt_of_cd (hB r) hy) u v hv]
  simp only [deriv_line_h (hA _) u v hv, deriv_line_h (hB _) u v hv]

lemma Jv_eq' (k : ℝ) (A B : R → ℂ → ℂ) (hA : ∀ r, ContDiffOn ℝ 2 (A r) upper)
    (hB : ∀ r, ContDiffOn ℝ 2 (B r) upper) (u v : ℝ) (hv : 0 < v) :
    Jv k A B u v = ((v ^ k : ℝ) : ℂ) * ∑ r, (-D1 (A r) I ⟨u, v⟩ * starRingEnd ℂ (B r ⟨u, v⟩) +
      A r ⟨u, v⟩ * starRingEnd ℂ (D1 (B r) I ⟨u, v⟩)) := by
  rw [Jv_eq k A B (fun y hy r => differentiableAt_of_cd (hA r) hy) (fun y hy r => differentiableAt_of_cd (hB r) hy) u v hv]
  simp only [deriv_line_v (hA _) u v hv, deriv_line_v (hB _) u v hv]

lemma continuousOn_Ju (k : ℝ) (A B : R → ℂ → ℂ) (hA : ∀ r, ContDiffOn ℝ 2 (A r) upper)
    (hB : ∀ r, ContDiffOn ℝ 2 (B r) upper) :
    ContinuousOn (fun p : ℝ × ℝ => Ju k A B p.1 p.2) {p : ℝ × ℝ | 0 < p.2} := by
  refine ContinuousOn.congr ?_ (fun p hp => Ju_eq' k A B hA hB p.1 p.2 hp)
  refine (contOn_rpow_plane k).mul (continuousOn_finset_sum _ fun r _ => ?_)
  have a0 := contOn_plane (hA r).continuousOn
  have b0 := contOn_plane (hB r).continuousOn
  have a1 := contOn_plane (continuousOn_D1 (hA r) 1)
  have b1 := contOn_plane (continuousOn_D1 (hB r) 1)
  have hc : ContinuousOn (fun p : ℝ × ℝ => (I * (k : ℂ) / (p.2 : ℂ))) {p : ℝ × ℝ | 0 < p.2} :=
    continuousOn_const.div (by fun_prop) fun p hp => by exact_mod_cast (ne_of_gt hp)
  exact (((a1.neg).mul (b0.star)).add (a0.mul (b1.star))).add ((hc.mul a0).mul b0.star)

lemma continuousOn_Jv (k : ℝ) (A B : R → ℂ → ℂ) (hA : ∀ r, ContDiffOn ℝ 2 (A r) upper)
    (hB : ∀ r, ContDiffOn ℝ 2 (B r) upper) :
    ContinuousOn (fun p : ℝ × ℝ => Jv k A B p.1 p.2) {p : ℝ × ℝ | 0 < p.2} := by
  refine ContinuousOn.congr ?_ (fun p hp => Jv_eq' k A B hA hB p.1 p.2 hp)
  refine (contOn_rpow_plane k).mul (continuousOn_finset_sum _ fun r _ => ?_)
  have a0 := contOn_plane (hA r).continuousOn
  have b0 := contOn_plane (hB r).continuousOn
  have a1 := contOn_plane (continuousOn_D1 (hA r) I)
  have b1 := contOn_plane (continuousOn_D1 (hB r) I)
  exact ((a1.neg).mul (b0.star)).add (a0.mul (b1.star))

lemma continuousOn_dJuLine (k : ℝ) (A B : R → ℂ → ℂ) (hA : ∀ r, ContDiffOn ℝ 2 (A r) upper)
    (hB : ∀ r, ContDiffOn ℝ 2 (B r) upper) :
    ContinuousOn (fun p : ℝ × ℝ => dJuLine k A B p.1 p.2) {p : ℝ × ℝ | 0 < p.2} := by
  have e : ∀ p : ℝ × ℝ, 0 < p.2 → dJuLine k A B p.1 p.2 = ((p.2 ^ k : ℝ) : ℂ) * ∑ r,
      (-D1 (D1 (A r) 1) 1 ⟨p.1, p.2⟩ * starRingEnd ℂ (B r ⟨p.1, p.2⟩) +
        A r ⟨p.1, p.2⟩ * starRingEnd ℂ (D1 (D1 (B r) 1) 1 ⟨p.1, p.2⟩) +
        (I * (k : ℂ) / (p.2 : ℂ)) * (D1 (A r) 1 ⟨p.1, p.2⟩ * starRingEnd ℂ (B r ⟨p.1, p.2⟩) +
          A r ⟨p.1, p.2⟩ * starRingEnd ℂ (D1 (B r) 1 ⟨p.1, p.2⟩))) := by
    intro p hp
    unfold dJuLine
    simp only [deriv2_line_h (hA _) p.1 p.2 hp, deriv2_line_h (hB _) p.1 p.2 hp,
      deriv_line_h (hA _) p.1 p.2 hp, deriv_line_h (hB _) p.1 p.2 hp]
  refine ContinuousOn.congr ?_ (fun p hp => e p hp)
  refine (contOn_rpow_plane k).mul (continuousOn_finset_sum _ fun r _ => ?_)
  have a0 := contOn_plane (hA r).continuousOn
  have b0 := contOn_plane (hB r).continuousOn
  have a1 := contOn_plane (continuousOn_D1 (hA r) 1)
  have b1 := contOn_plane (continuousOn_D1 (hB r) 1)
  have a2 := contOn_plane (continuousOn_D2 (hA r) 1 1)
  have b2 := contOn_plane (continuousOn_D2 (hB r) 1 1)
  have hc : ContinuousOn (fun p : ℝ × ℝ => (I * (k : ℂ) / (p.2 : ℂ))) {p : ℝ × ℝ | 0 < p.2} :=
    continuousOn_const.div (by fun_prop) fun p hp => by exact_mod_cast (ne_of_gt hp)
  exact (((a2.neg).mul (b0.star)).add (a0.mul (b2.star))).add (hc.mul ((a1.mul b0.star).add (a0.mul b1.star)))

lemma continuousOn_dJvLine (k : ℝ) (A B : R → ℂ → ℂ) (hA : ∀ r, ContDiffOn ℝ 2 (A r) upper)
    (hB : ∀ r, ContDiffOn ℝ 2 (B r) upper) :
    ContinuousOn (fun p : ℝ × ℝ => dJvLine k A B p.1 p.2) {p : ℝ × ℝ | 0 < p.2} := by
  have e : ∀ p : ℝ × ℝ, 0 < p.2 → dJvLine k A B p.1 p.2 = ((k * p.2 ^ (k - 1) : ℝ) : ℂ) * ∑ r,
      (-D1 (A r) I ⟨p.1, p.2⟩ * starRingEnd ℂ (B r ⟨p.1, p.2⟩) +
        A r ⟨p.1, p.2⟩ * starRingEnd ℂ (D1 (B r) I ⟨p.1, p.2⟩)) + ((p.2 ^ k : ℝ) : ℂ) * ∑ r,
      (-D1 (D1 (A r) I) I ⟨p.1, p.2⟩ * starRingEnd ℂ (B r ⟨p.1, p.2⟩) +
        A r ⟨p.1, p.2⟩ * starRingEnd ℂ (D1 (D1 (B r) I) I ⟨p.1, p.2⟩)) := by
    intro p hp
    unfold dJvLine
    simp only [deriv2_line_v (hA _) p.1 p.2 hp, deriv2_line_v (hB _) p.1 p.2 hp,
      deriv_line_v (hA _) p.1 p.2 hp, deriv_line_v (hB _) p.1 p.2 hp]
  refine ContinuousOn.congr ?_ (fun p hp => e p hp)
  have hk : ContinuousOn (fun p : ℝ × ℝ => ((k * p.2 ^ (k - 1) : ℝ) : ℂ)) {p : ℝ × ℝ | 0 < p.2} := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun p hp => Or.inl (ne_of_gt hp))
  refine (hk.mul (continuousOn_finset_sum _ fun r _ => ?_)).add
    ((contOn_rpow_plane k).mul (continuousOn_finset_sum _ fun r _ => ?_))
  · have a0 := contOn_plane (hA r).continuousOn
    have b0 := contOn_plane (hB r).continuousOn
    have a1 := contOn_plane (continuousOn_D1 (hA r) I)
    have b1 := contOn_plane (continuousOn_D1 (hB r) I)
    exact ((a1.neg).mul (b0.star)).add (a0.mul (b1.star))
  · have a0 := contOn_plane (hA r).continuousOn
    have b0 := contOn_plane (hB r).continuousOn
    have a2 := contOn_plane (continuousOn_D2 (hA r) I I)
    have b2 := contOn_plane (continuousOn_D2 (hB r) I I)
    exact ((a2.neg).mul (b0.star)).add (a0.mul (b2.star))

/-- `ω_z` is `ℝ`-linear in `h`: `ω_z(h) = Im h · J_u - Re h · J_v`. -/
lemma omega_linear (k : ℝ) (A B : R → ℂ → ℂ) (z h : ℂ) :
    omega k A B z h = h.im * omega k A B z I + h.re * omega k A B z 1 := by
  have hIh : I * h = (h.re : ℝ) • I + (h.im : ℝ) • (-1 : ℂ) := by
    apply Complex.ext <;> simp
  unfold omega
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hIh]
  simp only [map_add, map_smul, map_neg]
  simp only [Complex.real_smul, Complex.I_im, Complex.one_im, Complex.I_re,
    Complex.one_re, Complex.conj_ofReal, map_mul, map_add, map_neg, mul_one, map_sub, ofReal_one, ofReal_zero,
    show I * I = (-1 : ℂ) by simp, map_one, mul_zero, add_zero, mul_neg, neg_neg, zero_mul, I_mul_I]
  ring

lemma omega_eq_J (k : ℝ) (A B : R → ℂ → ℂ) (z h : ℂ) :
    omega k A B z h = Ju k A B z.re z.im * h.im - Jv k A B z.re z.im * h.re := by
  have hz : (⟨z.re, z.im⟩ : ℂ) = z := Complex.eta z
  unfold Ju Jv
  rw [hz, omega_linear k A B z h]
  ring

/-- The flux `(J_u, J_v)` of two `C²` vector functions satisfying a unitary `T`-law and a unitary
`S`-law with multiplier `s` satisfies all hypotheses of the divergence theorem on `fdo`
(except the cusp decay and integrability of the divergence). -/
theorem flux_of_laws (k : ℝ) (A B : R → ℂ → ℂ) (hA : ∀ r, ContDiffOn ℝ 2 (A r) upper)
    (hB : ∀ r, ContDiffOn ℝ 2 (B r) upper)
    (MT MS : R → R → ℂ) (hMT : IsUnitaryMat MT) (hMS : IsUnitaryMat MS) (s : ℂ → ℂ)
    (hAT : ∀ y : ℂ, 0 < y.im → ∀ r, A r (y + 1) = ∑ t, MT r t * A t y)
    (hBT : ∀ y : ℂ, 0 < y.im → ∀ r, B r (y + 1) = ∑ t, MT r t * B t y)
    (hs : ∀ y : ℂ, 0 < y.im → HasDerivAt s (k / y * s y) y)
    (hAS : ∀ y : ℂ, 0 < y.im → ∀ r, A r (-y⁻¹) = s y * ∑ t, MS r t * A t y)
    (hBS : ∀ y : ℂ, 0 < y.im → ∀ r, B r (-y⁻¹) = s y * ∑ t, MS r t * B t y)
    (hw : ∀ y : ℂ, 0 < y.im → (-y⁻¹).im ^ k * ‖s y‖ ^ 2 = y.im ^ k) :
    FdoStokes.Flux (Ju k A B) (Jv k A B) (dJuLine k A B) (dJvLine k A B) := by
  have hAd : ∀ y : ℂ, 0 < y.im → ∀ r, DifferentiableAt ℝ (A r) y :=
    fun y hy r => differentiableAt_of_cd (hA r) hy
  have hBd : ∀ y : ℂ, 0 < y.im → ∀ r, DifferentiableAt ℝ (B r) y :=
    fun y hy r => differentiableAt_of_cd (hB r) hy
  refine ⟨continuousOn_Ju k A B hA hB, continuousOn_Jv k A B hA hB, continuousOn_dJuLine k A B hA hB,
    continuousOn_dJvLine k A B hA hB, fun u v hv => (hasDerivAt_JuJv k A B hA hB u v hv).1,
    fun u v hv => (hasDerivAt_JuJv k A B hA hB u v hv).2, ?_, ?_⟩
  · intro u v hv
    have := omega_translate k A B MT hMT hAd hBd hAT hBT (⟨u, v⟩ : ℂ) hv I
    unfold Ju
    rwa [show (⟨u + 1, v⟩ : ℂ) = ⟨u, v⟩ + 1 from Complex.ext (by simp) (by simp)]
  · intro u v hu hv hsq
    have hz : 0 < (⟨u, v⟩ : ℂ).im := hv
    have key := omega_inverted k A B MS hMS s hs hAd hBd hAS hBS hw (⟨u, v⟩ : ℂ) hz (I * ⟨u, v⟩)
    have hz0 : (⟨u, v⟩ : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this; linarith
    have hn : Complex.normSq (⟨u, v⟩ : ℂ) = 1 := by
      rw [Complex.normSq_apply]; simp only []; nlinarith [hsq]
    have hinv : (⟨u, v⟩ : ℂ)⁻¹ = ⟨u, -v⟩ := by
      apply Complex.ext <;> simp [Complex.inv_re, Complex.inv_im, hn]
    have hW : -(⟨u, v⟩ : ℂ)⁻¹ = ⟨-u, v⟩ := by
      rw [hinv]; apply Complex.ext <;> simp
    have hh : I * (⟨u, v⟩ : ℂ) / (⟨u, v⟩ : ℂ) ^ 2 = ⟨v, u⟩ := by
      rw [pow_two, ← div_div, mul_div_cancel_right₀ _ hz0, div_eq_mul_inv, hinv]
      apply Complex.ext <;> simp
    rw [hW, hh, omega_eq_J k A B ⟨-u, v⟩, omega_eq_J k A B ⟨u, v⟩] at key
    simp at key
    linear_combination key

end DirichletWeylBound.POS.GreenFlux
