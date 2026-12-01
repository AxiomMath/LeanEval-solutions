module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SummableInterpolation

lemma pointwise {a A B w k : ℝ} (ha : 0≤a) (hA : 0≤A) (hB : 0≤B) (hw : 0≤w)
    (hk : 1<k) (haA : a≤A) (haB : a≤B*w^k) :
    a≤A^(1-1/k)*B^(1/k)*w := by
  have hk0 : 0<k := by linarith
  have ht : 0<1/k := one_div_pos.mpr hk0
  have ht1 : 1/k<1 := (div_lt_one hk0).mpr hk
  calc
    a = a^(1-1/k)*a^(1/k) := by rw [←Real.rpow_add' ha (by ring_nf;norm_num),sub_add_cancel,Real.rpow_one]
    _ ≤ A^(1-1/k)*(B*w^k)^(1/k) := by gcongr
    _ = _ := by rw [Real.mul_rpow hB (Real.rpow_nonneg hw _),←Real.rpow_mul hw,mul_one_div_cancel hk0.ne',Real.rpow_one];ring

/-- No positivity or nonvanishing assumption is imposed on A, B or the weights. -/
theorem sum_bound {ι : Type*} {a w : ι → ℝ} {A B k : ℝ}
    (ha : ∀i,0≤a i) (hw : ∀i,0≤w i) (hs : Summable w)
    (hA : 0≤A) (hB : 0≤B) (hk : 1<k)
    (haA : ∀i,a i≤A) (haB : ∀i,a i≤B*(w i)^k) :
    Summable a ∧ (∑' i,a i)≤A^(1-1/k)*B^(1/k)*(∑' i,w i) := by
  have hb (i : ι) := pointwise (ha i) hA hB (hw i) hk (haA i) (haB i)
  have hm := hs.mul_left (A^(1-1/k)*B^(1/k))
  have hsum := hm.of_nonneg_of_le ha hb
  refine ⟨hsum,?_⟩
  exact (hsum.tsum_le_tsum hb hm).trans_eq (hs.tsum_mul_left _)

end DirichletWeylBound.SummableInterpolation
