module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalAdmissibleScales

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalGoodBounds
open NaturalAdmissibleScales

lemma scale_one_le (s : DyadicSeries.Scale) (i : Fin 3) : 1≤DyadicPoisson.scales s i := by
  unfold DyadicPoisson.scales
  exact one_le_pow₀ (by norm_num)

lemma first_le_cube {q : ℕ} (hq : 2≤q) {T η d : ℝ} (_hT : 0≤T) (hTq : T≤q) (hη : η≤1)
    (s : DyadicSeries.Scale) (hs : Good q T η d s) : DyadicPoisson.scales s 0≤(q:ℝ)^3 := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hp : (q:ℝ)^η≤q := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1 hη
  calc
    _ ≤ (q:ℝ)*T*(q:ℝ)^η := hs.1
    _ ≤ (q:ℝ)*(q:ℝ)*(q:ℝ) := by gcongr
    _ = _ := by ring

lemma product_le_fifth {q : ℕ} (hq : 2≤q) {T η d : ℝ} (hT : 0≤T) (hTq : T≤q) (hη : η≤1)
    (hd : 1≤d) (s : DyadicSeries.Scale) (hs : Good q T η d s) :
    DyadicPoisson.scales s 1*DyadicPoisson.scales s 2≤(q:ℝ)^5 := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hp : (q:ℝ)^η≤q := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1 hη
  calc
    _ ≤ (q:ℝ)^2*T^2*(q:ℝ)^η := good_product hd s hs
    _ ≤ (q:ℝ)^2*(q:ℝ)^2*(q:ℝ) := by gcongr
    _ = _ := by ring

lemma scales_le_fifth {q : ℕ} (hq : 2≤q) {T η d : ℝ} (hT : 0≤T) (hTq : T≤q) (hη : η≤1)
    (hd : 1≤d) (s : DyadicSeries.Scale) (hs : Good q T η d s) (i : Fin 3) :
    DyadicPoisson.scales s i≤(q:ℝ)^5 := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hp := product_le_fifth hq hT hTq hη hd s hs
  fin_cases i
  · exact (first_le_cube hq hT hTq hη s hs).trans (pow_le_pow_right₀ hq1 (by norm_num))
  · exact (le_mul_of_one_le_right (DyadicPoisson.scales_pos s 1).le (scale_one_le s 2)).trans hp
  · exact (le_mul_of_one_le_left (DyadicPoisson.scales_pos s 2).le (scale_one_le s 1)).trans hp

lemma d_le_cube {q : ℕ} (hq : 2≤q) {T η d : ℝ} (hT : 0≤T) (hTq : T≤q) (hη : η≤1)
    (hd : 0≤d) (s : DyadicSeries.Scale) (hs : Good q T η d s) : d≤(q:ℝ)^3 := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hp : (q:ℝ)^η≤q := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1 hη
  have hP : 1≤DyadicPoisson.scales s 1*DyadicPoisson.scales s 2 :=
    one_le_mul_of_one_le_of_one_le (scale_one_le s 1) (scale_one_le s 2)
  have hsq : d^2≤(q:ℝ)^5 := by
    calc
      _ ≤ d^2*DyadicPoisson.scales s 1*DyadicPoisson.scales s 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hP (sq_nonneg d)]
      _ ≤ (q:ℝ)^2*T^2*(q:ℝ)^η := hs.2
      _ ≤ (q:ℝ)^2*(q:ℝ)^2*(q:ℝ) := by gcongr
      _ = _ := by ring
  apply (sq_le_sq₀ hd (by positivity)).mp
  have h56 : (q:ℝ)^5≤(q:ℝ)^6 := pow_le_pow_right₀ hq1 (by norm_num)
  exact hsq.trans (h56.trans_eq (by ring))

end DirichletWeylBound.NaturalGoodBounds
