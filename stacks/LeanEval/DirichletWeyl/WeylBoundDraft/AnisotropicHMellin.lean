module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HSeriesMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhaseSeparatedDual

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicHMellin
open Complex Real MeasureTheory Set ProductMellin GlobalHSeries

abbrev Space := HSeriesMellin.Space
abbrev Amplitude := (Fin 4 → ℂ) → ℝ → ℂ

/-- The actual extra spectral direction from Annals section 13. -/
def shift (σ : Fin 4 → ℝ) (t : Space) (y : ℝ) : Fin 4 → ℂ :=
  CubicPhaseMellin.shift (verticalLine σ t) y

lemma shift_slice (σ : Fin 4 → ℝ) (t : Space) (y : ℝ) :
    shift σ t y=DualLProduct.verticalSlice σ t.ofLp y := by
  rw [shift,PhaseSeparatedDual.shift_verticalLine,PhaseSeparatedDual.translate_verticalSlice]

lemma shift_re (σ : Fin 4 → ℝ) (t : Space) (y : ℝ) (i : Fin 4) :
    (shift σ t y i).re=σ i := by
  rw [shift_slice]
  fin_cases i <;> simp [DualLProduct.verticalSlice]

/-- All dyadic factors use the transverse Mellin variables; the extra phase keeps q^-iy. -/
def kernel (q : ℕ) (L : Fin 4 → ℝ) (F : Amplitude) (σ : Fin 4 → ℝ) (t : Space) (y : ℝ) : ℂ :=
  F (verticalLine σ t) y*(q:ℂ)^(-(y:ℂ)*I)*MellinScaling.factor L (verticalLine σ t)

/-- The literal five-variable inverse sample, with V separate from the length U. -/
def sample (q : ℕ) (L : Fin 4 → ℝ) (F : Amplitude) (σ : Fin 4 → ℝ) (V U : ℝ) (v : Index) : ℂ :=
  (V:ℂ)⁻¹*((2*Real.pi:ℝ)^4:ℂ)⁻¹ * ∫t : Space,∫y in Icc (-U) U,
    kernel q L F σ t y*powerWeight (shift σ t y) v

lemma norm_qphase (q : ℕ) [NeZero q] (y : ℝ) : ‖(q:ℂ)^(-(y:ℂ)*I)‖=1 := by
  have h := Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast NeZero.pos q : (0:ℝ)<q) (-(y:ℂ)*I)
  simpa using h

lemma norm_kernel (q : ℕ) [NeZero q] (L : Fin 4 → ℝ) (hL : ∀ i,0<L i)
    (F : Amplitude) (σ : Fin 4 → ℝ) (t : Space) (y : ℝ) :
    ‖kernel q L F σ t y‖=‖F (verticalLine σ t) y‖*(∏i,L i^(σ i)) := by
  simp only [kernel,norm_mul,norm_qphase,MellinScaling.norm_factor L hL,mul_one]

lemma ratio_power {x : Space} (hx : x∈positive) (z : ℂ) :
    (CubicPhaseMellin.ratio x:ℂ)^z=
      (x 0:ℂ)^z*(x 1:ℂ)^z*(x 2:ℂ)^z/(x 3:ℂ)^z := by
  unfold CubicPhaseMellin.ratio
  rw [ofReal_div,Complex.div_cpow_ofReal_nonneg (mul_nonneg (mul_nonneg (hx 0).le (hx 1).le) (hx 2).le) (hx 3).le,
    ofReal_mul,Complex.mul_cpow_ofReal_nonneg (mul_nonneg (hx 0).le (hx 1).le) (hx 2).le,
    ofReal_mul,Complex.mul_cpow_ofReal_nonneg (hx 0).le (hx 1).le]

/-- The signed y shift is exactly the actual cubic-ratio oscillation, without a modulus substitute. -/
lemma shifted_power {x : Space} (hx : x∈positive) (s : Fin 4 → ℂ) (y : ℝ) :
    (∏i,(x i:ℂ)^(-CubicPhaseMellin.shift s y i))=
      (CubicPhaseMellin.ratio x:ℂ)^((y:ℂ)*I)*(∏i,(x i:ℂ)^(-s i)) := by
  have hn (i : Fin 4) : (x i:ℂ)≠0 := by exact_mod_cast (hx i).ne'
  rw [ratio_power hx,Fin.prod_univ_four,Fin.prod_univ_four]
  change (x 0:ℂ)^(-(s 0-(y:ℂ)*I))*(x 1:ℂ)^(-(s 1-(y:ℂ)*I))*
    (x 2:ℂ)^(-(s 2-(y:ℂ)*I))*(x 3:ℂ)^(-(s 3+(y:ℂ)*I)) = _
  have he (a b : ℂ) : -(a-b)=-a+b := by ring
  rw [he,he,he,neg_add,Complex.cpow_add _ _ (hn 0),Complex.cpow_add _ _ (hn 1),
    Complex.cpow_add _ _ (hn 2),Complex.cpow_add _ _ (hn 3)]
  simp only [Complex.cpow_neg]
  ring

/-- The modulus in the extra phase is the original c=q*r, while the fourth inverse coordinate is r. -/
lemma modulus_phase (q : ℕ) [NeZero q] {x : Space} (hx : x∈positive) (y : ℝ) :
    (q:ℂ)^(-(y:ℂ)*I)*(CubicPhaseMellin.ratio x:ℂ)^((y:ℂ)*I)=
      (CubicPhaseMellin.ratio x/(q:ℝ):ℂ)^((y:ℂ)*I) := by
  have hq : (0:ℝ)≤q := Nat.cast_nonneg q
  rw [Complex.div_cpow_ofReal_nonneg (CubicPhaseMellin.ratio_pos hx).le hq,
    neg_mul,Complex.cpow_neg]
  simp only [ofReal_natCast]
  ring

lemma norm_term_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (σ : Fin 4 → ℝ) (t : Space) (y : ℝ) (v : Index) :
    ‖SignedHSeries.term χ w (shift σ t y) v‖=
      ‖SignedHSeries.term χ w (fun i => (σ i:ℂ)) v‖ := by
  simp only [HSeriesMellin.term_eq,norm_mul,norm_powerWeight,realWeight,shift_re,ofReal_re]

lemma continuous_term_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (σ : Fin 4 → ℝ) (v : Index) :
    Continuous (fun p : Space×ℝ => SignedHSeries.term χ w (shift σ p.1 p.2) v) := by
  simp only [HSeriesMellin.term_eq,powerWeight,shift_slice,DualLProduct.verticalSlice]
  fun_prop

end DirichletWeylBound.AnisotropicHMellin
