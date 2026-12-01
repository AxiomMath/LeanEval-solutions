module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaDivisorCoefficients

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.SignedDivisorPair
open BinaryThetaDivisorCoefficients

/-- All signed divisors are exactly the disjoint positive and negative images of natural divisors. -/
theorem finset_eq (n : ℤ) (hn : n ≠ 0) :
    divisors n hn = n.natAbs.divisors.image (fun d : ℕ => (d : ℤ)) ∪
      n.natAbs.divisors.image (fun d : ℕ => -(d : ℤ)) := by
  classical
  ext c
  simp only [mem_divisors, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hc
    have hd : c.natAbs ∈ n.natAbs.divisors := Nat.mem_divisors.mpr
      ⟨Int.natAbs_dvd_natAbs.mpr hc, Int.natAbs_ne_zero.mpr hn⟩
    rcases Int.natAbs_eq c with h | h
    · exact Or.inl ⟨c.natAbs,hd,h.symm⟩
    · exact Or.inr ⟨c.natAbs,hd,h.symm⟩
  · rintro (⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩)
    · exact Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hd)
    · exact neg_dvd.mpr (Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hd))

/-- Exact signed divisor pairing for any additive-valued summand; neither sign is discarded. -/
theorem sum {M : Type*} [AddCommMonoid M] (n : ℤ) (hn : n ≠ 0) (F : ℤ → M) :
    (∑ c ∈ divisors n hn, F c) =
      ∑ d ∈ n.natAbs.divisors, (F (d : ℤ) + F (-(d : ℤ))) := by
  classical
  rw [finset_eq n hn]
  have hd : Disjoint (n.natAbs.divisors.image (fun d : ℕ => (d : ℤ)))
      (n.natAbs.divisors.image (fun d : ℕ => -(d : ℤ))) := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hc
    obtain ⟨e,he',heq⟩ := Finset.mem_image.mp hc'
    have hd0 := Nat.pos_of_mem_divisors hd
    omega
  rw [Finset.sum_union hd, Finset.sum_image, Finset.sum_image, ← Finset.sum_add_distrib]
  · intro a ha b hb hab
    apply Int.ofNat.inj
    exact neg_injective hab
  · intro a ha b hb hab
    apply Int.ofNat.inj
    exact hab
end DirichletWeylBound.SignedDivisorPair
