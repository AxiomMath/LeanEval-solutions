module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SupportedZeroFrequencyDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.SupportedZeroNumerology

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SupportedZeroCoefficient
open SupportedZeroNumerology

/-- Actual supported arithmetic coefficient after the external modulus weight. -/
def coefficient (q r : ℕ) (N : Fin 3 → ℝ) (R : ℝ) : ℝ :=
  (N 0*N 1*N 2)/((q:ℝ)^2*((q:ℝ)*r)^3) *
    SupportedZeroFrequencyDecay.bound q r (N 0/((q:ℝ)*r*R))
      (N 1/((q:ℝ)*r*R)) (N 2/((q:ℝ)*r*R))

theorem coefficient_eq (q r : ℕ) (hq : 0 < q) (hr : 0 < r)
    (N : Fin 3 → ℝ) (hN : ∀ i, 0 < N i) (R : ℝ) :
    coefficient q r N R =
      regular q ((q:ℝ)*r) R (N 1) (N 2) q.divisors.card +
      if r=1 then exceptional q (N 0*N 1*N 2) R (N 1) (N 2) q.divisors.card else 0 := by
  have hq0 : (q:ℝ) ≠ 0 := by positivity
  have hc0 : (q:ℝ)*(r:ℝ) ≠ 0 := by positivity
  have hn := (hN 0).ne'
  have ha := (hN 1).ne'
  have hb := (hN 2).ne'
  unfold coefficient SupportedZeroFrequencyDecay.bound SupportedZeroFrequencyDecay.nonzeroMass ZeroFrequencyDecay.mass
  simp only [inv_div]
  by_cases hr1 : r=1
  · subst r
    simp only [ite_true,Nat.cast_one,mul_one]
    unfold regular exceptional
    field_simp
    ring
  · simp only [hr1,ite_false,add_zero]
    unfold regular
    field_simp
    ring

theorem sum_le (s : Finset ℕ) (q : ℕ) (hq : 0 < q) (N : Fin 3 → ℝ)
    (hN : ∀ i, 1 ≤ N i) (R : ℕ → ℝ) {C U B Z : ℝ}
    (hC : (q:ℝ)/2 ≤ C) (hU : 1 ≤ U) (hZ : 0 ≤ Z)
    (hB : N 1*N 2 ≤ (q:ℝ)^2*B)
    (hV : 1 ∈ s → (N 0*N 1*N 2)/(q:ℝ)^2 ≤ Z)
    (hs : ∀ r ∈ s, 0 < r ∧ C/2 ≤ (q:ℝ)*r ∧ (q:ℝ)*r ≤ 2*C)
    (hR : ∀ r ∈ s, 0 ≤ R r ∧ R r ≤ U) :
    (∑ r ∈ s, coefficient q r N (R r)) ≤
      (96*B+9*Z)*U^2*(q.divisors.card:ℝ)^2 := by
  have hN0 : 0 ≤ N 0 := (by norm_num : (0:ℝ) ≤ 1).trans (hN 0)
  have hN1 : 0 ≤ N 1 := (by norm_num : (0:ℝ) ≤ 1).trans (hN 1)
  have hN2 : 0 ≤ N 2 := (by norm_num : (0:ℝ) ≤ 1).trans (hN 2)
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hτ : (1:ℝ) ≤ q.divisors.card := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨1,Nat.one_mem_divisors.mpr hq.ne'⟩)
  have hreg := regular_sum_loss s R hq0 hC hU (hN 1) (hN 2) hτ hB hs hR
  have heq : (∑ r ∈ s, coefficient q r N (R r)) =
      (∑ r ∈ s, regular q ((q:ℝ)*r) (R r) (N 1) (N 2) q.divisors.card) +
      if 1 ∈ s then exceptional q (N 0*N 1*N 2) (R 1) (N 1) (N 2) q.divisors.card else 0 := by
    calc
      _ = ∑ r ∈ s, (regular q ((q:ℝ)*r) (R r) (N 1) (N 2) q.divisors.card +
          if r=1 then exceptional q (N 0*N 1*N 2) (R r) (N 1) (N 2) q.divisors.card else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact coefficient_eq q r hq (hs r hr).1 N (fun i => lt_of_lt_of_le zero_lt_one (hN i)) (R r)
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  rw [heq]
  have hex : (if 1 ∈ s then exceptional q (N 0*N 1*N 2) (R 1) (N 1) (N 2) q.divisors.card else 0) ≤
      9*Z*U^2*(q.divisors.card:ℝ)^2 := by
    split_ifs with h1
    · exact exceptional_le hq0 (by positivity) (hV h1) (hR 1 h1).1 (hR 1 h1).2 hU (hN 1) (hN 2) hτ
    · positivity
  nlinarith

/-- Polynomial height bound on the actual low-height physical ranges. -/
theorem physical_sum_le (s : Finset ℕ) (q : ℕ) (hq : 0 < q) (N : Fin 3 → ℝ)
    (hN : ∀ i, 1 ≤ N i) (R : ℕ → ℝ) {C T D : ℝ}
    (hC : (q:ℝ)/2 ≤ C) (hT : 1 ≤ T) (hD : 1 ≤ D)
    (hpair : N 1*N 2 ≤ (q:ℝ)^2*T^2*D^2)
    (hX : Real.sqrt (N 0*N 1*N 2)/C ≤ T^2*D)
    (hs : ∀ r ∈ s, 0 < r ∧ C/2 ≤ (q:ℝ)*r ∧ (q:ℝ)*r ≤ 2*C)
    (hR : ∀ r ∈ s, 0 ≤ R r ∧ R r ≤ 3*T^3*D) :
    (∑ r ∈ s, coefficient q r N (R r)) ≤
      1188*T^10*D^4*(q.divisors.card:ℝ)^2 := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hT0 : 0 ≤ T := by positivity
  have hD0 : 0 ≤ D := by positivity
  have hN0 := (hN 0)
  have hN1 := (hN 1)
  have hN2 := (hN 2)
  have hV0 : 0 ≤ N 0*N 1*N 2 := by positivity
  have hU : 1 ≤ 3*T^3*D := by
    have hp : 1 ≤ T^3 := one_le_pow₀ hT
    nlinarith [mul_le_mul hp hD (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ T^3)]
  have hV (h1 : 1 ∈ s) : (N 0*N 1*N 2)/(q:ℝ)^2 ≤ 4*T^4*D^2 := by
    have hCq : C ≤ 2*q := by simpa using (show C ≤ 2*((q:ℝ)*1) by linarith [(hs 1 h1).2.1])
    have hW : Real.sqrt (N 0*N 1*N 2)/(q:ℝ) ≤ 2*T^2*D := by
      calc
        _ ≤ (C*(T^2*D))/(q:ℝ) := by
          apply div_le_div_of_nonneg_right _ hq0.le
          simpa [mul_comm] using (div_le_iff₀ hC0).mp hX
        _ ≤ (2*q*(T^2*D))/(q:ℝ) := by gcongr
        _ = _ := by field_simp
    calc
      _ = (Real.sqrt (N 0*N 1*N 2)/(q:ℝ))^2 := by rw [div_pow,Real.sq_sqrt hV0]
      _ ≤ (2*T^2*D)^2 := by gcongr
      _ = _ := by ring
  have hb : N 1*N 2 ≤ (q:ℝ)^2*(T^2*D^2) := by nlinarith [hpair]
  have h := sum_le s q hq N hN R hC hU (by positivity : 0 ≤ 4*T^4*D^2) hb hV hs hR
  calc
    _ ≤ (96*(T^2*D^2)+9*(4*T^4*D^2))*(3*T^3*D)^2*(q.divisors.card:ℝ)^2 := h
    _ ≤ (96*(T^4*D^2)+9*(4*T^4*D^2))*(3*T^3*D)^2*(q.divisors.card:ℝ)^2 := by
      gcongr
      norm_num
    _ = _ := by ring

end DirichletWeylBound.SupportedZeroCoefficient
