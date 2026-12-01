module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallScale

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.ShortSinhScale

/-- Both the true nonstationary remainder and the true packet tail save a power of the growing width. -/
lemma remainder (n : ℕ) {T Δ H R : ℝ} (hH : 1≤H) (hHD : H≤Δ) (hDT : Δ^2≤T) (hR : 0<R) :
    (Δ/T)^n+1/Δ/(1+Δ*R)^n≤(1+1/R^n)/H^n := by
  have hD : 1≤Δ := hH.trans hHD
  have hD0 : 0<Δ := by linarith
  have hH0 : 0<H := by linarith
  have hT0 : 0<T := by nlinarith
  have hDH : Δ*H≤T := (mul_le_mul_of_nonneg_left hHD hD0.le).trans (by nlinarith)
  have hnear : (Δ/T)^n≤1/H^n := by
    have hr : Δ/T≤1/H := (div_le_div_iff₀ hT0 hH0).mpr (by simpa using hDH)
    exact (pow_le_pow_left₀ (by positivity) hr n).trans_eq (by rw [div_pow,one_pow])
  have htail : 1/Δ/(1+Δ*R)^n≤(1/R^n)/H^n := by
    calc
      _ ≤ 1/(1+Δ*R)^n := div_le_div_of_nonneg_right ((one_div_le_one_div_of_le zero_lt_one hD).trans_eq (by norm_num)) (by positivity)
      _ ≤ 1/(H*R)^n := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hHD hR.le]) n)
      _ = _ := by rw [mul_pow]; ring
  exact (add_le_add hnear htail).trans_eq (by ring)

end DirichletWeylBound.ShortSinhScale
