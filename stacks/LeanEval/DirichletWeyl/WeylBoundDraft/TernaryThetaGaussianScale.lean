module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSchwartz
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaGaussianScale
open TernaryGaussianLattice TernaryThetaSchwartz

def weight (n : ℤ) : ℝ := 1/(1+|(n:ℝ)|)^2

lemma weight_nonneg (n : ℤ) : 0≤weight n := by unfold weight;positivity

lemma summable_weight : Summable weight := by
  have hn : Summable (fun n : ℕ => 1/(1+(n:ℝ))^2) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)).comp_injective
      (i:=fun n : ℕ => n+1) (fun _ _ h => Nat.add_right_cancel h)
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,add_comm] using h
  apply Summable.of_nat_of_neg
  · simpa [weight] using hn
  · simpa [weight] using hn

def tripleWeight (w : Fin 3→ℤ) : ℝ := weight (w 0)*(weight (w 1)*weight (w 2))

lemma tripleWeight_nonneg (w : Fin 3→ℤ) : 0≤tripleWeight w :=
  mul_nonneg (weight_nonneg _) (mul_nonneg (weight_nonneg _) (weight_nonneg _))

lemma summable_tripleWeight : Summable tripleWeight := by
  have h12 : Summable (fun p : ℤ×ℤ => weight p.1*weight p.2) :=
    Summable.mul_of_nonneg (f:=weight) (g:=weight) summable_weight summable_weight weight_nonneg weight_nonneg
  have h : Summable (fun p : ℤ×ℤ×ℤ => weight p.1*(weight p.2.1*weight p.2.2)) :=
    Summable.mul_of_nonneg (f:=weight) (g:=fun p : ℤ×ℤ => weight p.1*weight p.2)
      summable_weight h12 weight_nonneg
      (fun p => mul_nonneg (weight_nonneg _) (weight_nonneg _))
  exact h.comp_injective (i:=fun w : Fin 3→ℤ => (w 0,w 1,w 2)) triple_injective

lemma scalar_bound {a : ℝ} (ha : 0<a) :
    ∃C : ℝ,0≤C ∧ ∀y : ℝ,1≤y → ∀x : ℝ,
      Real.exp (-a*(x/y)^2)≤C*y^2/(1+|x|)^2 := by
  obtain ⟨C,hC,h⟩ := gaussian_weight_bound ha 2
  refine ⟨C,hC,?_⟩
  intro y hy x
  have hyp : 0<y := lt_of_lt_of_le zero_lt_one hy
  have he : y^2*(1+|x/y|)^2=(y+|x|)^2 := by
    rw [abs_div,abs_of_pos hyp]
    field_simp
  have hmul := mul_le_mul_of_nonneg_left (h (x/y)) (sq_nonneg y)
  rw [←mul_assoc,he] at hmul
  have hsq : (1+|x|)^2≤(y+|x|)^2 := by gcongr
  apply (le_div_iff₀ (by positivity : 0<(1+|x|)^2)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-a*(x/y)^2)).le]

/-- A fixed summable lattice weight gives a uniform degree-six bound for scaled Gaussians. -/
lemma ternary_bound {a : ℝ} (ha : 0<a) :
    ∃C : ℝ,0≤C ∧ ∀y : ℝ,1≤y → ∀w : Fin 3→ℤ,
      Real.exp (-a*‖real w‖^2/y^2)≤C*y^6*tripleWeight w := by
  obtain ⟨C,hC,h⟩ := scalar_bound (show 0<a/3 by positivity)
  refine ⟨C^3,by positivity,?_⟩
  intro y hy w
  have hyp : 0<y := lt_of_lt_of_le zero_lt_one hy
  have hg : Real.exp (-a*‖real w‖^2/y^2)≤
      Real.exp (-(a/3)*((w 0:ℝ)/y)^2)*
        (Real.exp (-(a/3)*((w 1:ℝ)/y)^2)*Real.exp (-(a/3)*((w 2:ℝ)/y)^2)) := by
    rw [←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have he : -(a/3)*((w 0:ℝ)/y)^2+(-(a/3)*((w 1:ℝ)/y)^2+-(a/3)*((w 2:ℝ)/y)^2)=
        -(a/3)*((w 0:ℝ)^2+(w 1:ℝ)^2+(w 2:ℝ)^2)/y^2 := by ring
    rw [he]
    apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hyp)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (sum_sq_le w) ha.le]
  apply hg.trans
  have hm := mul_le_mul (h y hy (w 0))
    (mul_le_mul (h y hy (w 1)) (h y hy (w 2)) (by positivity) (by positivity))
    (by positivity) (by positivity)
  convert hm using 1
  unfold tripleWeight weight
  ring

end DirichletWeylBound.TernaryThetaGaussianScale
