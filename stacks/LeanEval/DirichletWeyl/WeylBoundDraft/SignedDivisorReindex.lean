module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaDivisorCoefficients

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.SignedDivisorReindex
open BinaryThetaDivisorCoefficients

/-- Within the exact hyperbola c*k=n*q, the frequency is a q-multiple exactly when c divides n. -/
theorem quotient_multiple {n q c : ℤ} (hn : n ≠ 0) (hq : q ≠ 0) (hc : c ∣ n*q) :
    q ∣ n*q/c ↔ c ∣ n := by
  have hc0 : c ≠ 0 := by
    intro he
    subst c
    exact mul_ne_zero hn hq (zero_dvd_iff.mp hc)
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d,?_⟩
    apply mul_right_cancel₀ hq
    calc n*q = c*(n*q/c) := (Int.mul_ediv_cancel' hc).symm
         _ = (c*d)*q := by rw [hd]; ring
  · rintro ⟨d,hd⟩
    rw [hd, mul_assoc, Int.mul_ediv_cancel_left _ hc0]
    exact dvd_mul_left q d

/-- Exact reindexing of the signed divisors divisible by a nonzero modulus. -/
theorem sum_multiples {M : Type*} [AddCommMonoid M] (n q : ℤ)
    (hn : n ≠ 0) (hq : q ≠ 0) (F : ℤ → M) :
    (∑ c ∈ divisors (n*q) (mul_ne_zero hn hq), if q ∣ c then F c else 0) =
      ∑ d ∈ divisors n hn, F (q*d) := by
  classical
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun d _ => q*d)
  · intro d hd
    refine Finset.mem_filter.mpr ⟨?_,dvd_mul_right q d⟩
    apply (mem_divisors _ _ _).mpr
    have hdn := (mem_divisors _ _ _).mp hd
    simpa only [mul_comm n q] using mul_dvd_mul_left q hdn
  · intro d hd e he hde
    exact mul_left_cancel₀ hq hde
  · intro c hc
    obtain ⟨hc,hqc⟩ := Finset.mem_filter.mp hc
    obtain ⟨d,rfl⟩ := hqc
    refine ⟨d,?_,rfl⟩
    apply (mem_divisors _ _ _).mpr
    have hdc := (mem_divisors _ _ _).mp hc
    rw [mul_comm n q] at hdc
    exact (mul_dvd_mul_iff_left hq).mp hdc
  · intro d hd
    rfl

/-- The zero-frequency divisor condition cuts the full signed divisor set down to divisors of n. -/
theorem sum_frequency {M : Type*} [AddCommMonoid M] (n q : ℤ)
    (hn : n ≠ 0) (hq : q ≠ 0) (F : ℤ → M) :
    (∑ c ∈ divisors (n*q) (mul_ne_zero hn hq), if q ∣ n*q/c then F c else 0) =
      ∑ c ∈ divisors n hn, F c := by
  classical
  calc
    _ = ∑ c ∈ divisors (n*q) (mul_ne_zero hn hq), if c ∣ n then F c else 0 := by
      apply Finset.sum_congr rfl
      intro c hc
      simp only [quotient_multiple hn hq ((mem_divisors _ _ _).mp hc)]
    _ = ∑ c ∈ divisors n hn, F c := by
      rw [← Finset.sum_filter]
      congr 1
      ext c
      simp only [Finset.mem_filter, mem_divisors]
      exact ⟨fun h => h.2, fun h => ⟨dvd_trans h (dvd_mul_right n q),h⟩⟩

end DirichletWeylBound.SignedDivisorReindex
