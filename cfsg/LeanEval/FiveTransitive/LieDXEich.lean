module

public import LeanEval.FiveTransitive.LieBSL2
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

public section

/-! Eichler `SL₂`'s in characteristic `2`: for a hyperbolic pair `(e, f)` and a vector `ξ` of norm `1`
orthogonal to both, `SL₂(K)` acts isometrically on `W`. -/

namespace CFSG.Applications.LeanEval.FiveTransitive.DX

open QuadraticMap Matrix CFSG.Applications.LeanEval.FiveTransitive.SL2

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

/-- Entries. -/
@[expose] def en (g : Matrix.SpecialLinearGroup (Fin 2) K) (i j : Fin 2) : K :=
  (g : Matrix (Fin 2) (Fin 2) K) i j

@[expose] def eA (g : Matrix.SpecialLinearGroup (Fin 2) K) (a p d : K) : K :=
  en g 0 0 ^ 2 * a + en g 0 0 * en g 0 1 * p + en g 0 1 ^ 2 * d

@[expose] def eD (g : Matrix.SpecialLinearGroup (Fin 2) K) (a p d : K) : K :=
  en g 1 0 ^ 2 * a + en g 1 0 * en g 1 1 * p + en g 1 1 ^ 2 * d

@[expose] def eS (g : Matrix.SpecialLinearGroup (Fin 2) K) (a p d : K) : K :=
  en g 0 0 * en g 1 0 * a + en g 0 1 * en g 1 0 * p + en g 0 1 * en g 1 1 * d

theorem en_det (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    en g 0 0 * en g 1 1 - en g 0 1 * en g 1 0 = 1 := by
  have := g.2
  rw [Matrix.det_fin_two] at this
  exact this

theorem en_mul (g h : Matrix.SpecialLinearGroup (Fin 2) K) (i j : Fin 2) :
    en (g * h) i j = en g i 0 * en h 0 j + en g i 1 * en h 1 j := by
  simp [en, Matrix.mul_apply, Fin.sum_univ_two]

section Ident

variable (h2 : (2 : K) = 0) (g h : Matrix.SpecialLinearGroup (Fin 2) K) (a p d : K)

include h2 in
theorem eA_mul : eA g (eA h a p d) p (eD h a p d) = eA (g * h) a p d := by
  have hg := en_det g
  have hh := en_det h
  simp only [eA, eD, en_mul]
  linear_combination (en g 0 0 * en g 0 1 * p) * hh +
    (-(a * en g 0 0 * en g 0 1 * en h 0 0 * en h 1 0) - d * en g 0 0 * en g 0 1 * en h 0 1 * en h 1 1
      - en g 0 0 * en g 0 1 * en h 0 0 * en h 1 1 * p + en g 0 0 * en g 0 1 * p) * h2

include h2 in
theorem eD_mul : eD g (eA h a p d) p (eD h a p d) = eD (g * h) a p d := by
  have hg := en_det g
  have hh := en_det h
  simp only [eA, eD, en_mul]
  linear_combination (en g 1 0 * en g 1 1 * p) * hh +
    (-(a * en g 1 0 * en g 1 1 * en h 0 0 * en h 1 0) - d * en g 1 0 * en g 1 1 * en h 0 1 * en h 1 1
      - en g 1 0 * en g 1 1 * en h 0 0 * en h 1 1 * p + en g 1 0 * en g 1 1 * p) * h2

include h2 in
theorem eS_mul : eS h a p d + eS g (eA h a p d) p (eD h a p d) = eS (g * h) a p d := by
  have hg := en_det g
  have hh := en_det h
  simp only [eA, eS, eD, en_mul]
  linear_combination (a * en h 0 0 * en h 1 0 + d * en h 0 1 * en h 1 1 + en h 0 1 * en h 1 0 * p) * hg +
    (en g 0 1 * en g 1 0 * p) * hh +
    (-(a * en g 0 0 * en g 1 1 * en h 0 0 * en h 1 0) + a * en h 0 0 * en h 1 0
      - d * en g 0 0 * en g 1 1 * en h 0 1 * en h 1 1 + d * en h 0 1 * en h 1 1
      - en g 0 0 * en g 1 1 * en h 0 1 * en h 1 0 * p - en g 0 1 * en g 1 0 * en h 0 0 * en h 1 1 * p
      + en g 0 1 * en g 1 0 * en h 0 1 * en h 1 0 * p + en g 0 1 * en g 1 0 * p
      + en h 0 1 * en h 1 0 * p) * h2

include h2 in
theorem eAD_iso : eA g a p d * eD g a p d + eS g a p d ^ 2 + eS g a p d * p = a * d := by
  have hg := en_det g
  simp only [eA, eS, eD]
  linear_combination (a * d * en g 0 0 * en g 1 1 + a * d * en g 0 1 * en g 1 0 + a * d +
    a * en g 0 0 * en g 1 0 * p + d * en g 0 1 * en g 1 1 * p + en g 0 1 * en g 1 0 * p ^ 2) * hg +
    (en g 0 0 ^ 2 * en g 1 0 ^ 2 * a ^ 2 + a * d * en g 0 0 * en g 0 1 * en g 1 0 * en g 1 1
      + a * d * en g 0 1 ^ 2 * en g 1 0 ^ 2 + a * d * en g 0 1 * en g 1 0
      + 2 * a * en g 0 0 * en g 0 1 * en g 1 0 ^ 2 * p + a * en g 0 0 * en g 1 0 * p
      + d ^ 2 * en g 0 1 ^ 2 * en g 1 1 ^ 2 + 2 * d * en g 0 1 ^ 2 * en g 1 0 * en g 1 1 * p
      + d * en g 0 1 * en g 1 1 * p + en g 0 1 ^ 2 * en g 1 0 ^ 2 * p ^ 2 + en g 0 1 * en g 1 0 * p ^ 2)
      * h2

end Ident


/-- Eichler data: a hyperbolic pair `(e, f)` and a norm-one vector `ξ` orthogonal to both. -/
structure EichData (QW : QuadraticForm K W) where
  e : W
  f : W
  ξ : W
  he : QW e = 0
  hf : QW f = 0
  hef : polar QW e f = 1
  hξe : polar QW ξ e = 0
  hξf : polar QW ξ f = 0
  hξ : QW ξ = 1

namespace EichData

variable {QW : QuadraticForm K W} (E : EichData QW)

/-- The coordinate functionals. -/
@[expose] noncomputable def la : W →ₗ[K] K := (polarBilin QW).flip E.f
@[expose] noncomputable def ld : W →ₗ[K] K := (polarBilin QW).flip E.e
@[expose] noncomputable def lp : W →ₗ[K] K := (polarBilin QW).flip E.ξ

theorem la_apply (w : W) : E.la w = polar QW w E.f := rfl
theorem ld_apply (w : W) : E.ld w = polar QW w E.e := rfl
theorem lp_apply (w : W) : E.lp w = polar QW w E.ξ := rfl

/-- The Eichler map attached to `g ∈ SL₂`. -/
@[expose] noncomputable def emap (g : Matrix.SpecialLinearGroup (Fin 2) K) : W →ₗ[K] W :=
  LinearMap.id +
    ((en g 0 0 ^ 2 - 1) • E.la + (en g 0 0 * en g 0 1) • E.lp + en g 0 1 ^ 2 • E.ld).smulRight E.e +
    ((en g 1 0 ^ 2) • E.la + (en g 1 0 * en g 1 1) • E.lp + (en g 1 1 ^ 2 - 1) • E.ld).smulRight E.f +
    ((en g 0 0 * en g 1 0) • E.la + (en g 0 1 * en g 1 0) • E.lp + (en g 0 1 * en g 1 1) • E.ld).smulRight E.ξ

theorem emap_apply (g : Matrix.SpecialLinearGroup (Fin 2) K) (w : W) :
    E.emap g w = w + (eA g (polar QW w E.f) (polar QW w E.ξ) (polar QW w E.e) - polar QW w E.f) • E.e +
      (eD g (polar QW w E.f) (polar QW w E.ξ) (polar QW w E.e) - polar QW w E.e) • E.f +
      eS g (polar QW w E.f) (polar QW w E.ξ) (polar QW w E.e) • E.ξ := by
  simp only [emap, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    la_apply, ld_apply, lp_apply, smul_eq_mul, eA, eD, eS]
  module



theorem polar_fe : polar QW E.f E.e = 1 := by rw [polar_comm]; exact E.hef
theorem polar_ee : polar QW E.e E.e = 0 := by rw [polar_self, E.he]; simp
theorem polar_ff : polar QW E.f E.f = 0 := by rw [polar_self, E.hf]; simp
theorem polar_eξ : polar QW E.e E.ξ = 0 := by rw [polar_comm]; exact E.hξe
theorem polar_fξ : polar QW E.f E.ξ = 0 := by rw [polar_comm]; exact E.hξf
theorem polar_ξξ (h2 : (2 : K) = 0) : polar QW E.ξ E.ξ = 0 := by
  rw [polar_self, E.hξ]; simpa using h2

variable (g h : Matrix.SpecialLinearGroup (Fin 2) K) (w : W)

/-- The polar coordinates `(a, p, d)` of `emap g w` are `(A, p, D)`. -/
theorem emap_polar (h2 : (2 : K) = 0) :
    polar QW (E.emap g w) E.f = eA g (polar QW w E.f) (polar QW w E.ξ) (polar QW w E.e) ∧
    polar QW (E.emap g w) E.ξ = polar QW w E.ξ ∧
    polar QW (E.emap g w) E.e = eD g (polar QW w E.f) (polar QW w E.ξ) (polar QW w E.e) := by
  rw [emap_apply]
  simp only [polar_add_left, polar_smul_left, E.hef, polar_fe, polar_ee, polar_ff, polar_eξ, polar_fξ,
    E.hξe, E.hξf, polar_ξξ E h2]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem emap_mul (h2 : (2 : K) = 0) : E.emap g (E.emap h w) = E.emap (g * h) w := by
  obtain ⟨h1, h3, h4⟩ := E.emap_polar h w h2
  rw [E.emap_apply g (E.emap h w), h1, h3, h4, E.emap_apply h w, E.emap_apply (g * h) w,
    ← eA_mul h2 g h, ← eD_mul h2 g h, ← eS_mul h2 g h]
  module



theorem emap_one : E.emap 1 w = w := by
  rw [emap_apply]
  simp [eA, eD, eS, en]

theorem emap_iso (h2 : (2 : K) = 0) : QW (E.emap g w) = QW w := by
  rw [emap_apply]
  have key := eAD_iso h2 g (polar QW w E.f) (polar QW w E.ξ) (polar QW w E.e)
  generalize eA g (polar QW w E.f) (polar QW w E.ξ) (polar QW w E.e) = A at key ⊢
  generalize eD g (polar QW w E.f) (polar QW w E.ξ) (polar QW w E.e) = D at key ⊢
  generalize eS g (polar QW w E.f) (polar QW w E.ξ) (polar QW w E.e) = S at key ⊢
  rw [QuadraticMap.map_add QW, QuadraticMap.map_add QW, QuadraticMap.map_add QW]
  simp only [QuadraticMap.map_smul, polar_add_left, polar_add_right,
    polar_smul_left, polar_smul_right, E.he, E.hf, E.hξ, E.hef, polar_eξ, polar_fξ, smul_eq_mul]
  linear_combination key



/-- The Eichler map as a linear automorphism. -/
@[expose] noncomputable def eEquiv (h2 : (2 : K) = 0) (g : Matrix.SpecialLinearGroup (Fin 2) K) : W ≃ₗ[K] W :=
  LinearEquiv.ofLinear (E.emap g) (E.emap g⁻¹)
    (LinearMap.ext fun w => by
      show E.emap g (E.emap g⁻¹ w) = w
      rw [E.emap_mul g g⁻¹ w h2, mul_inv_cancel, E.emap_one])
    (LinearMap.ext fun w => by
      show E.emap g⁻¹ (E.emap g w) = w
      rw [E.emap_mul g⁻¹ g w h2, inv_mul_cancel, E.emap_one])

theorem eEquiv_apply (h2 : (2 : K) = 0) (g : Matrix.SpecialLinearGroup (Fin 2) K) (w : W) :
    E.eEquiv h2 g w = E.emap g w := rfl

/-- The Eichler homomorphism `SL₂(K) → O(W)`. -/
@[expose] noncomputable def eHom (h2 : (2 : K) = 0) : Matrix.SpecialLinearGroup (Fin 2) K →* (W ≃ₗ[K] W) where
  toFun := E.eEquiv h2
  map_one' := by ext w; rw [eEquiv_apply, emap_one]; rfl
  map_mul' g h := by ext w; show E.emap (g * h) w = E.emap g (E.emap h w); rw [E.emap_mul g h w h2]

theorem eHom_apply (h2 : (2 : K) = 0) (g : Matrix.SpecialLinearGroup (Fin 2) K) (w : W) :
    E.eHom h2 g w = E.emap g w := rfl

theorem eHom_iso (h2 : (2 : K) = 0) (g : Matrix.SpecialLinearGroup (Fin 2) K) (w : W) :
    QW (E.eHom h2 g w) = QW w := E.emap_iso g w h2

theorem eHom_tU (h2 : (2 : K) = 0) (c : K) (w : W) :
    E.eHom h2 (tU c) w = w + (c * polar QW w E.ξ + c ^ 2 * polar QW w E.e) • E.e +
      (c * polar QW w E.e) • E.ξ := by
  rw [eHom_apply, emap_apply]
  simp [eA, eD, eS, en, tU]
  module

theorem eHom_tL (h2 : (2 : K) = 0) (c : K) (w : W) :
    E.eHom h2 (tL c) w = w + (c ^ 2 * polar QW w E.f + c * polar QW w E.ξ) • E.f +
      (c * polar QW w E.f) • E.ξ := by
  rw [eHom_apply, emap_apply]
  simp [eA, eD, eS, en, tL]

end EichData

end CFSG.Applications.LeanEval.FiveTransitive.DX
