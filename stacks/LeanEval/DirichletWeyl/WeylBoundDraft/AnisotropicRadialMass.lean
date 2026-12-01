module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicLatticePower
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.AnisotropicRadialMass

abbrev Space := EuclideanSpace ℝ (Fin 3)
def point (a : Fin 3 → ℝ) (m : Fin 3 → ℤ) : Space := WithLp.toLp 2 (fun i => a i*(m i:ℝ))
def weight (p P : ℝ) (a : Fin 3 → ℝ) (m : Fin 3 → ℤ) : ℝ := (1+‖point a m‖/P)^(-p)

lemma nonneg (p : ℝ) {P : ℝ} (hP : 0<P) (a : Fin 3 → ℝ) (m : Fin 3 → ℤ) :
    0≤weight p P a m := by unfold weight;positivity

lemma le_product {p P : ℝ} (hp : 0<p) (hP : 0<P) (a : Fin 3 → ℝ) (m : Fin 3 → ℤ) :
    weight p P a m ≤ AnisotropicLatticePower.weight (p/3) (fun i => a i/P) m := by
  have hc (i : Fin 3) : (1+‖point a m‖/P)^(-(p/3))≤
      AnisotropicLatticePower.line (p/3) (a i/P) (m i) := by
    unfold AnisotropicLatticePower.line AnisotropicLatticePower.kernel
    have hi : |a i*(m i:ℝ)|≤‖point a m‖ := by
      exact (show |(point a m) i|≤‖point a m‖ from by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (point a m) i)
    rw [show a i/P*(m i:ℝ)=(a i*(m i:ℝ))/P by ring,abs_div,abs_of_pos hP]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    gcongr
  have he : weight p P a m=((1+‖point a m‖/P)^(-(p/3)))^3 := by
    unfold weight
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [he,AnisotropicLatticePower.weight,Fin.prod_univ_three,mul_assoc]
  calc
    _ = (1+‖point a m‖/P)^(-(p/3))*((1+‖point a m‖/P)^(-(p/3))*(1+‖point a m‖/P)^(-(p/3))) := by ring
    _ ≤ _ := mul_le_mul (hc 0) (mul_le_mul (hc 1) (hc 2) (by positivity)
      (AnisotropicLatticePower.line_nonneg _ _ _)) (by positivity) (AnisotropicLatticePower.line_nonneg _ _ _)

/-- Exact dimension-three radial mass, with one scale factor per coordinate. -/
theorem mass_bound (p : ℝ) (hp : 3<p) : ∃C : ℝ,0<C ∧ ∀(P : ℝ),0<P →
    ∀a : Fin 3 → ℝ,(∀i,0<a i) → Summable (weight p P a) ∧
      (∑'m,weight p P a m)≤C*∏i,(1+P/a i) := by
  obtain ⟨C,hC,hb⟩ := AnisotropicLatticePower.mass_bound (p/3) (by linarith)
  refine ⟨C,hC,?_⟩
  intro P hP a ha
  obtain ⟨hs,hb⟩ := hb (fun i => a i/P) (fun i => div_pos (ha i) hP)
  have hle := le_product (by linarith : 0<p) hP a
  have hsum : Summable (weight p P a) := by
    change Summable (fun m => weight p P a m)
    exact Summable.of_nonneg_of_le (nonneg p hP a) hle hs
  refine ⟨hsum,(hsum.tsum_le_tsum hle hs).trans (hb.trans_eq ?_)⟩
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  field_simp

lemma scale_product {P : ℝ} (hP : 1≤P) (a : Fin 3 → ℝ) (ha : ∀i,0<a i) :
    (∏i,(1+P/a i))≤P^3*∏i,(1+1/a i) := by
  calc
    _ ≤ ∏i,P*(1+1/a i) := by
      apply Finset.prod_le_prod₀
      · intro i _;have hai:=ha i;positivity
      · intro i _;have hai:=ha i;rw [mul_add,mul_one,mul_one_div];linarith
    _ = _ := by rw [Finset.prod_mul_distrib];simp

end DirichletWeylBound.AnisotropicRadialMass
