module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedDivisorReindex
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryTwoAdic

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.SignedDivisorMiddle
open BinaryThetaDivisorCoefficients BoundaryTwoAdic

/-- Exact middle-stratum reindexing retains both signs and every ramified divisor. -/
theorem sum {M : Type*} [AddCommMonoid M] (n : ℤ) (hn : n ≠ 0) (F : ℤ → M) :
    (∑ c ∈ divisors (n*4) (mul_ne_zero hn (by norm_num)),
      if (c : ZMod 4) = 2 then F c else 0) =
    ∑ d ∈ divisors n hn, if ¬(2 : ℤ) ∣ d then F (2*d) else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun d _ => 2*d)
  · intro d hd
    obtain ⟨hd,ho⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · apply (mem_divisors _ _ _).mpr
      obtain ⟨e,he⟩ := (mem_divisors _ _ _).mp hd
      exact ⟨2*e,by rw [he]; ring⟩
    · exact_mod_cast (middle_iff d).mpr ho
  · intro d hd e he hde
    omega
  · intro c hc
    obtain ⟨hc,hm⟩ := Finset.mem_filter.mp hc
    obtain ⟨d,hd⟩ := two_dvd_of_middle hm
    have ho : ¬(2 : ℤ) ∣ d := (middle_iff d).mp (by exact_mod_cast hd ▸ hm)
    refine ⟨d, Finset.mem_filter.mpr ⟨?_,ho⟩,hd.symm⟩
    apply (mem_divisors _ _ _).mpr
    apply odd_dvd_cancel ho
    have hdc := (mem_divisors _ _ _).mp hc
    rw [hd, show n*4 = 2*(n*2) by ring] at hdc
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdc
  · intro d hd
    rfl
end DirichletWeylBound.SignedDivisorMiddle
