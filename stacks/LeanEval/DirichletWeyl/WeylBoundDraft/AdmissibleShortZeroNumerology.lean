module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SupportedZeroCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortZeroNumerology
open Real

/-- The arithmetic factor multiplying the genuine normalized zero-mode Fourier estimate. -/
def coefficient (q r : ℕ) (N : Fin 3 → ℝ) (R Δ : ℝ) : ℝ :=
  Δ*sqrt (N 0*N 1*N 2)/((q:ℝ)^2*((q:ℝ)*r)^2)*
    SupportedZeroFrequencyDecay.bound q r (N 0/((q:ℝ)*r*R))
      (N 1/((q:ℝ)*r*R)) (N 2/((q:ℝ)*r*R))

/-- Exact normalization saves c/sqrt(N), before any shell estimate or summation. -/
theorem coefficient_eq (q r : ℕ) (hq : 0<q) (hr : 0<r) (N : Fin 3 → ℝ)
    (hN : ∀i,0<N i) (R Δ : ℝ) :
    coefficient q r N R Δ=Δ*((q:ℝ)*r/sqrt (N 0*N 1*N 2))*
      SupportedZeroCoefficient.coefficient q r N R := by
  have hV : 0<N 0*N 1*N 2 := mul_pos (mul_pos (hN 0) (hN 1)) (hN 2)
  have hs : sqrt (N 0*N 1*N 2)≠0 := (sqrt_pos.mpr hV).ne'
  have he := sq_sqrt hV.le
  unfold coefficient SupportedZeroCoefficient.coefficient
  field_simp
  rw [he]
  ring

/-- The supported zero arithmetic has the short-height T² loss, with the r=1 exception
controlled by the same square-root geometry. Frequency loss D is explicit. -/
theorem supported_short_sum_le (s : Finset ℕ) (q : ℕ) (hq : 0<q) (N : Fin 3 → ℝ)
    (hN : ∀i,1≤N i) (R : ℕ → ℝ) {C T D : ℝ}
    (hC : (q:ℝ)/2≤C) (hT : 1≤T) (hD : 1≤D)
    (hpair : N 1*N 2≤(q:ℝ)^2*T^2*D^2)
    (hX : sqrt (N 0*N 1*N 2)/C≤T*D)
    (hs : ∀r∈s,0<r ∧ C/2≤(q:ℝ)*r ∧ (q:ℝ)*r≤2*C)
    (hR : ∀r∈s,0≤R r ∧ R r≤D) :
    (∑r∈s,SupportedZeroCoefficient.coefficient q r N (R r))≤
      132*T^2*D^4*(q.divisors.card:ℝ)^2 := by
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hC0 : 0<C := lt_of_lt_of_le (by positivity) hC
  have hn0 := hN 0
  have hn1 := hN 1
  have hn2 := hN 2
  have hV0 : 0≤N 0*N 1*N 2 := by positivity
  have hV (h1 : 1∈s) : (N 0*N 1*N 2)/(q:ℝ)^2≤4*T^2*D^2 := by
    have hCq : C≤2*q := by simpa using (show C≤2*((q:ℝ)*1) by linarith [(hs 1 h1).2.1])
    have hW : sqrt (N 0*N 1*N 2)/(q:ℝ)≤2*T*D := by
      calc
        _ ≤ (C*(T*D))/(q:ℝ) := by
          apply div_le_div_of_nonneg_right _ hq0.le
          simpa [mul_comm] using (div_le_iff₀ hC0).mp hX
        _ ≤ (2*q*(T*D))/(q:ℝ) := by gcongr
        _ = _ := by field_simp
    calc
      _ = (sqrt (N 0*N 1*N 2)/(q:ℝ))^2 := by rw [div_pow,sq_sqrt hV0]
      _ ≤ (2*T*D)^2 := by gcongr
      _ = _ := by ring
  have hb : N 1*N 2≤(q:ℝ)^2*(T^2*D^2) := by nlinarith [hpair]
  have h := SupportedZeroCoefficient.sum_le s q hq N hN R hC hD
    (by positivity : 0≤4*T^2*D^2) hb hV hs hR
  calc
    _ ≤ (96*(T^2*D^2)+9*(4*T^2*D^2))*D^2*(q.divisors.card:ℝ)^2 := h
    _ = _ := by ring

/-- All zero-coordinate planes, including the exceptional first plane at r=1, have the
sharp Delta*T arithmetic scale under the actual short transform and shell geometry. -/
theorem sum_le (s : Finset ℕ) (q : ℕ) (hq : 0<q) (N : Fin 3 → ℝ)
    (hN : ∀i,1≤N i) (R : ℕ → ℝ) {C T D Δ : ℝ}
    (hC : (q:ℝ)/2≤C) (hT : 1≤T) (hD : 1≤D) (hΔ : 0≤Δ)
    (hpair : N 1*N 2≤(q:ℝ)^2*T^2*D^2)
    (hXlo : T≤sqrt (N 0*N 1*N 2)/C)
    (hXhi : sqrt (N 0*N 1*N 2)/C≤T*D)
    (hs : ∀r∈s,0<r ∧ C/2≤(q:ℝ)*r ∧ (q:ℝ)*r≤2*C)
    (hR : ∀r∈s,0<R r ∧ R r≤D) :
    (∑r∈s,coefficient q r N (R r) Δ)≤264*Δ*T*D^4*(q.divisors.card:ℝ)^2 := by
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hC0 : 0<C := lt_of_lt_of_le (by positivity) hC
  have hT0 : 0<T := by linarith
  have hn0 := hN 0
  have hn1 := hN 1
  have hn2 := hN 2
  have hV : 0<N 0*N 1*N 2 := by positivity
  have hV0 := sqrt_pos.mpr hV
  have hcoef (r : ℕ) (hr : r∈s) : 0≤SupportedZeroCoefficient.coefficient q r N (R r) := by
    have hr0 : (0:ℝ)<r := by exact_mod_cast (hs r hr).1
    have hR0 := (hR r hr).1
    unfold SupportedZeroCoefficient.coefficient SupportedZeroFrequencyDecay.bound
      SupportedZeroFrequencyDecay.nonzeroMass ZeroFrequencyDecay.mass
    split_ifs <;> positivity
  have hratio (r : ℕ) (hr : r∈s) : (q:ℝ)*r/sqrt (N 0*N 1*N 2)≤2/T := by
    rw [div_le_div_iff₀ hV0 hT0]
    have hx := (le_div_iff₀ hC0).mp hXlo
    have hm := mul_le_mul_of_nonneg_right (hs r hr).2.2 hT0.le
    nlinarith
  calc
    _ ≤ ∑r∈s,(2*Δ/T)*SupportedZeroCoefficient.coefficient q r N (R r) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [coefficient_eq q r hq (hs r hr).1 N (fun i=>lt_of_lt_of_le zero_lt_one (hN i))]
      apply mul_le_mul_of_nonneg_right _ (hcoef r hr)
      calc
        _ ≤ Δ*(2/T) := mul_le_mul_of_nonneg_left (hratio r hr) hΔ
        _ = _ := by ring
    _ = (2*Δ/T)*∑r∈s,SupportedZeroCoefficient.coefficient q r N (R r) := by rw [Finset.mul_sum]
    _ ≤ (2*Δ/T)*(132*T^2*D^4*(q.divisors.card:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (supported_short_sum_le s q hq N hN R hC hT hD hpair hXhi hs
        (fun r hr=>⟨(hR r hr).1.le,(hR r hr).2⟩)) (by positivity)
    _ = _ := by field_simp;ring

end DirichletWeylBound.AdmissibleShortZeroNumerology
