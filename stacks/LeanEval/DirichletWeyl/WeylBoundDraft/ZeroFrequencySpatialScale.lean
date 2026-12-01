module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ZeroFrequencySpatialScale

/-- The full size of the hyperbolic height and all three rescaled Fourier frequencies. -/
def size (H : ℝ) (m : Fin 3→ℝ) : ℝ := H+∑i,|m i|

def decay (m : Fin 3→ℝ) : ℝ := ∏i : Fin 3,(1+|m i|)⁻¹^2

lemma size_pos {H : ℝ} (hH : 0<H) (m : Fin 3→ℝ) : 0<size H m :=
  add_pos_of_pos_of_nonneg hH (Finset.sum_nonneg (fun _ _=>abs_nonneg _))

lemma regularize (n : ℕ) {z U A B : ℝ} (hz : 0<z) (hA : 0≤A) (hB : 0≤B)
    (ha : U≤A) (hb : U≤B*(1/z)^n) : U≤((A+B)*2^n)/(1+z)^n := by
  by_cases hz1 : z≤1
  · apply ha.trans
    apply (le_div_iff₀ (by positivity : 0<(1+z)^n)).mpr
    calc
      A*(1+z)^n ≤ A*2^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) n) hA
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity)
  · have hr : 1/z≤2/(1+z) := (div_le_div_iff₀ hz (by positivity)).mpr (by linarith)
    have hp := pow_le_pow_left₀ (by positivity : 0≤1/z) hr n
    simp only [div_pow,one_pow] at hp
    calc
      U ≤ B*(1/z)^n := hb
      _ ≤ B*(2^n/(1+z)^n) := by simpa only [div_pow,one_pow] using mul_le_mul_of_nonneg_left hp hB
      _ ≤ (A+B)*(2^n/(1+z)^n) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity)
      _ = _ := by ring

lemma product_bound (n : ℕ) {H : ℝ} (hH : 0≤H) (m : Fin 3→ℝ) :
    1/(1+size H m)^(n+6)≤(1/(1+H)^n)*decay m := by
  have hz : 0<1+size H m := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (add_nonneg hH (Finset.sum_nonneg (fun i _=>abs_nonneg (m i))))
  have hH' : 1+H≤1+size H m := by
    have hsum : 0≤∑i : Fin 3,|m i| := Finset.sum_nonneg (fun i _=>abs_nonneg (m i))
    dsimp [size]
    linarith
  have hm (i : Fin 3) : 1+|m i|≤1+size H m := by
    have hi : |m i|≤∑j : Fin 3,|m j| := Finset.single_le_sum (f:=fun j : Fin 3=>|m j|) (fun j _=>abs_nonneg (m j)) (Finset.mem_univ i)
    dsimp [size]
    linarith
  have hd : (1+H)^n*((1+|m 0|)^2*(1+|m 1|)^2*(1+|m 2|)^2)≤(1+size H m)^(n+6) := by
    calc
      _ ≤ (1+size H m)^n*((1+size H m)^2*(1+size H m)^2*(1+size H m)^2) := by
        gcongr <;> linarith [hm 0,hm 1,hm 2]
      _ = _ := by rw [pow_add];ring
  calc
    _ ≤ 1/((1+H)^n*((1+|m 0|)^2*(1+|m 1|)^2*(1+|m 2|)^2)) :=
      one_div_le_one_div_of_le (by positivity) hd
    _ = _ := by
      simp only [decay,Fin.prod_univ_three,one_div,mul_inv_rev,inv_pow]
      ring

end DirichletWeylBound.ZeroFrequencySpatialScale
