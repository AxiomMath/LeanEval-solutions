module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.DyadicTailDecay

def decay (B Q d x y z : ℝ) : ℝ := (1+x/Q)^(-B)*(1+d^2*y*z/Q^2)^(-B)
def outside (Q δ d x y z : ℝ) : Prop := Q^(1+δ)<x ∨ Q^(2+δ)<d^2*y*z

lemma decay_pos (B : ℝ) {Q d x y z : ℝ} (hQ : 0<Q) (hd : 0<d) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    0<decay B Q d x y z := by unfold decay;positivity

lemma decay_add (B b : ℝ) {Q d x y z : ℝ} (hQ : 0<Q) (hd : 0<d) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    decay (B+b) Q d x y z=decay B Q d x y z*decay b Q d x y z := by
  unfold decay
  rw [neg_add,Real.rpow_add (by positivity),Real.rpow_add (by positivity)]
  ring

lemma decay_power (B p : ℝ) {Q d x y z : ℝ} (hQ : 0<Q) (hd : 0<d) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    (decay B Q d x y z)^p=decay (B*p) Q d x y z := by
  unfold decay
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul (by positivity),←Real.rpow_mul (by positivity)]
  congr 2 <;> ring

/-- Five powers suffice for absolute d/dyadic summation after the coarse V^4 bound. -/
lemma base_bound {Q d x y z : ℝ} (hQ : 0<Q) (hd : 0<d) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    d⁻¹*(x*y*z)^4*decay 5 Q d x y z≤Q^15*(d^11)⁻¹*(x*y*z)⁻¹ := by
  have h1 : (1+x/Q)^(-5:ℝ)≤(x/Q)^(-5:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h2 : (1+d^2*y*z/Q^2)^(-5:ℝ)≤(d^2*y*z/Q^2)^(-5:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  calc
    _ ≤ d⁻¹*(x*y*z)^4*((x/Q)^(-5:ℝ)*(d^2*y*z/Q^2)^(-5:ℝ)) := by
      unfold decay
      gcongr
    _ = _ := by
      rw [Real.rpow_neg (by positivity),Real.rpow_neg (by positivity)]
      norm_num only [Real.rpow_ofNat]
      field_simp

/-- A strict violation of either genuine cutoff supplies the entire extra tail power. -/
lemma tail_bound {Q δ b d x y z : ℝ} (hQ : 0<Q) (hb : 0<b)
    (hd : 0<d) (hx : 0<x) (hy : 0<y) (hz : 0<z) (hout : outside Q δ d x y z) :
    decay b Q d x y z≤Q^(-δ*b) := by
  have h1 : (1+x/Q)^(-b)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith)
  have h2 : (1+d^2*y*z/Q^2)^(-b)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith)
  have hp : (Q^δ)^(-b)=Q^(-δ*b) := by rw [←Real.rpow_mul hQ.le];congr 1;ring
  rcases hout with hout|hout
  · have hratio : Q^δ<x/Q := by
      apply (lt_div_iff₀ hQ).mpr
      rw [Real.rpow_add hQ,Real.rpow_one] at hout
      nlinarith
    unfold decay
    calc
      _ ≤ (1+x/Q)^(-b) := mul_le_of_le_one_right (by positivity) h2
      _ ≤ (Q^δ)^(-b) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = _ := hp
  · have hratio : Q^δ<d^2*y*z/Q^2 := by
      apply (lt_div_iff₀ (pow_pos hQ 2)).mpr
      rw [Real.rpow_add hQ,Real.rpow_two] at hout
      nlinarith
    unfold decay
    calc
      _ ≤ (1+d^2*y*z/Q^2)^(-b) := mul_le_of_le_one_left (by positivity) h1
      _ ≤ (Q^δ)^(-b) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = _ := hp

lemma combined_tail_bound {Q δ b d x y z : ℝ} (hQ : 0<Q) (hb : 0<b)
    (hd : 0<d) (hx : 0<x) (hy : 0<y) (hz : 0<z) (hout : outside Q δ d x y z) :
    d⁻¹*(x*y*z)^4*decay (5+b) Q d x y z≤
      Q^(15-δ*b)*(d^11)⁻¹*(x*y*z)⁻¹ := by
  rw [decay_add 5 b hQ hd hx hy hz]
  calc
    _ = (d⁻¹*(x*y*z)^4*decay 5 Q d x y z)*decay b Q d x y z := by ring
    _ ≤ (Q^15*(d^11)⁻¹*(x*y*z)⁻¹)*Q^(-δ*b) :=
      mul_le_mul (base_bound hQ hd hx hy hz) (tail_bound hQ hb hd hx hy hz hout)
        (decay_pos b hQ hd hx hy hz).le (by positivity)
    _ = _ := by rw [Real.rpow_sub hQ,show -δ*b=-(δ*b) by ring,Real.rpow_neg hQ.le];norm_num only [Real.rpow_ofNat];ring

end DirichletWeylBound.DyadicTailDecay
