module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryCompletedDivisorMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveDivisorMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryDivisorMellin
open Classical Complex MeasureTheory Set BinaryPartialGaussianSeries
variable (q : ℕ) [NeZero q]

/-- The actual signed Gaussian term is the reciprocal-Gaussian density, with exact negative DFT. -/
lemma term_density (K : ZMod q→ZMod q→ℂ) (s : ℂ) {y t : ℝ} (hy : 0<y) (ht : 0<t)
    {n c : ℤ} (hc : c≠0) (hd : c∣n*(q:ℤ)) :
    (t:ℂ)^(s-1)*(((t/(q:ℝ))/y:ℂ)^(-(1/2:ℂ))*term q K y (t/q) 0 (c,n*(q:ℤ)/c))=
      BoundaryPartialFourier.value q K (c:ZMod q) (-(n*(q:ℤ)/c):ZMod q)*
        PositiveDivisorMellin.density s (q:ℝ) y |(c:ℝ)| |(n:ℝ)| t := by
  have hq : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hcR : (c:ℝ)≠0 := by exact_mod_cast hc
  have hm : ((n*(q:ℤ)/c:ℤ):ℝ)=(n:ℝ)*(q:ℝ)/(c:ℝ) := by
    apply (eq_div_iff hcR).mpr
    have he : c*(n*(q:ℤ)/c)=n*(q:ℤ) := Int.mul_ediv_cancel' hd
    have heR : (c:ℝ)*((n*(q:ℤ)/c:ℤ):ℝ)=(n:ℝ)*(q:ℝ) := by exact_mod_cast he
    simpa only [mul_comm] using heR
  have he1 : -(Real.pi*(t/(q:ℝ))*y)*(c:ℝ)^2=-(Real.pi*y*|(c:ℝ)|^2/(q:ℝ))*t := by
    rw [sq_abs]
    ring
  have he2 : -(Real.pi*y/((q:ℝ)^2*(t/(q:ℝ))))*((n*(q:ℤ)/c:ℤ):ℝ)^2=
      -(Real.pi*y*|(n:ℝ)|^2*(q:ℝ)/|(c:ℝ)|^2)/t := by
    rw [hm,sq_abs,sq_abs]
    field_simp
  unfold term
  simp only [Complex.ofReal_zero,mul_zero,zero_div,Complex.exp_zero,mul_one]
  rw [he1,he2,Complex.ofReal_exp,Complex.ofReal_exp]
  simp only [PositiveDivisorMellin.density,Complex.ofReal_div,Complex.ofReal_natCast,Int.cast_neg]
  ring

lemma integrable_term (K : ZMod q→ZMod q→ℂ) {s : ℂ} (hs : 1/2<s.re)
    {y : ℝ} (hy : 0<y) {n c : ℤ} (hc : c≠0) (hd : c∣n*(q:ℤ)) :
    IntegrableOn (fun t : ℝ=>(t:ℂ)^(s-1)*(((t/(q:ℝ))/y:ℂ)^(-(1/2:ℂ))*term q K y (t/q) 0 (c,n*(q:ℤ)/c))) (Ioi 0) := by
  have hcR : 0 < |(c:ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  have hi := PositiveDivisorMellin.integrable_density (N:=|(n:ℝ)|) hs
    (show 0<(q:ℝ) by exact_mod_cast NeZero.pos q) hy hcR
  apply (hi.const_mul (BoundaryPartialFourier.value q K (c:ZMod q) (-(n*(q:ℤ)/c):ZMod q))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (term_density q K s hy ht hc hd).symm

/-- Exact Mellin value of each original signed divisor term. -/
lemma integral_term (K : ZMod q→ZMod q→ℂ) (s : ℂ) {y : ℝ} (hy : 0<y)
    {n c : ℤ} (hn : n≠0) (hc : c≠0) (hd : c∣n*(q:ℤ)) :
    (∫t : ℝ in Ioi 0,(t:ℂ)^(s-1)*(((t/(q:ℝ))/y:ℂ)^(-(1/2:ℂ))*term q K y (t/q) 0 (c,n*(q:ℤ)/c)))=
      BoundaryPartialFourier.value q K (c:ZMod q) (-(n*(q:ℤ)/c):ZMod q)*
        (2*(q:ℂ)^s*(Real.sqrt y:ℂ)*((|(n:ℝ)|:ℝ):ℂ)^(s-1/2)*((|(c:ℝ)|:ℝ):ℂ)^(1-2*s)*
          BesselK.K (s-1/2) (2*Real.pi*|(n:ℝ)| * y)) := by
  calc
    _=BoundaryPartialFourier.value q K (c:ZMod q) (-(n*(q:ℤ)/c):ZMod q)*
        (∫t : ℝ in Ioi 0,PositiveDivisorMellin.density s (q:ℝ) y |(c:ℝ)| |(n:ℝ)| t) := by
      rw [←integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht=>term_density q K s hy ht hc hd
    _=_ := by
      rw [PositiveDivisorMellin.integral_density s (by exact_mod_cast NeZero.pos q) hy
        (abs_pos.mpr (by exact_mod_cast hc)) (abs_pos.mpr (by exact_mod_cast hn))]
      simp only [Complex.ofReal_natCast]

end DirichletWeylBound.BinaryDivisorMellin
