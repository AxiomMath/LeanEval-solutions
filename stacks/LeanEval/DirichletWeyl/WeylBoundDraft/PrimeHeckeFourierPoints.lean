module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeAction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeFourierPoints
open OnePoint PrimeHeckeRepresentatives PrimeHeckeAction KloostermanCosets
open MeasureTheory
open scoped MatrixGroups

/-- Literal horizontal slice, without a cusp-atlas choice. -/
def line (F : UpperHalfPlane → ℂ) (y x : ℝ) : ℂ :=
  F (UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ))

lemma line_periodic {F : UpperHalfPlane → ℂ}
    (hF : ∀ (n : ℤ) z, F (translation n • z)=F z) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (line F y) 1 := by
  intro x
  have he : UpperHalfPlane.ofComplex (⟨x+1,y⟩:ℂ) =
      translation 1 • UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ) := by
    apply UpperHalfPlane.ext
    rw [translation_eq_T_zpow,UpperHalfPlane.modular_T_zpow_smul]
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x+1,y⟩:ℂ)) hy,
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x,y⟩:ℂ)) hy,Complex.ext_iff,add_comm]
  change F _=F _
  rw [he,hF]

variable (p : ℕ) [Fact p.Prime]

lemma finite_line_point (b : ZMod p) (x y : ℝ) (hy : 0 < y) :
    real p (b : Index p) • UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ) =
      UpperHalfPlane.ofComplex (⟨(x+b.val)/p,y/p⟩:ℂ) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply UpperHalfPlane.ext
  rw [finite_point]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x,y⟩:ℂ)) hy,
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨(x+b.val)/p,y/p⟩:ℂ)) (div_pos hy hp)]
  apply Complex.ext <;> simp only [Complex.div_re,Complex.div_im,Complex.add_re,Complex.add_im,
    Complex.natCast_re,Complex.natCast_im,Complex.normSq_apply,
    mul_zero,add_zero] <;> field_simp <;> ring

lemma infinite_line_point (x y : ℝ) (hy : 0 < y) :
    real p ∞ • UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ) =
      UpperHalfPlane.ofComplex (⟨(p:ℝ)*x,(p:ℝ)*y⟩:ℂ) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply UpperHalfPlane.ext
  rw [infinite_point]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x,y⟩:ℂ)) hy,
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨(p:ℝ)*x,(p:ℝ)*y⟩:ℂ)) (mul_pos hp hy)]
  apply Complex.ext <;> simp

/-- Every actual Hecke branch acts at its exact transformed height. -/
lemma line_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (y x : ℝ) (hy : 0 < y) :
    line (apply p χ F) y x = (Real.sqrt p:ℂ)⁻¹*
      ((∑ b : ZMod p, line F (y/p) ((x+b.val)/p))+
        (χ⁻¹ (p:ZMod q))^2*line F ((p:ℝ)*y) ((p:ℝ)*x)) := by
  simp only [line,apply,sum_formula,finite_line_point p _ x y hy,infinite_line_point p x y hy]

end DirichletWeylBound.PrimeHeckeFourierPoints
