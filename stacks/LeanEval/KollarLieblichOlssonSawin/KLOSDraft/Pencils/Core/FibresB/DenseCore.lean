module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Dominance

set_option maxSynthPendingDepth 3

/-!
# Lifting primes over a prime ideal of an integral extension-like ring (helper for `Dense`)

Let `φ : S → C` be a finite-type ring map out of a domain and `P ⊂ C` a prime with
`φ⁻¹(P) = 0`. Then there is `e ≠ 0` in `S` such that every prime of `S` avoiding `e` is the
contraction of a prime of `C` containing `P` (apply `exists_ne_zero_forall_prime_comap` to
`S ↪ C ⧸ P`).
-/

@[expose] public noncomputable section

universe u

namespace KLOS.FibresB.Dense

theorem exists_ne_zero_forall_prime_lift {S C : Type u} [CommRing S] [IsDomain S] [CommRing C]
    (φ : S →+* C) (hφ : φ.FiniteType) (P : Ideal C) [P.IsPrime]
    (hP : ∀ s, φ s ∈ P → s = 0) :
    ∃ e : S, e ≠ 0 ∧ ∀ 𝔭 : Ideal S, 𝔭.IsPrime → e ∉ 𝔭 →
      ∃ Q : Ideal C, Q.IsPrime ∧ P ≤ Q ∧ Q.comap φ = 𝔭 := by
  letI : Algebra S C := φ.toAlgebra
  haveI : Algebra.FiniteType S C := hφ
  haveI : Algebra.FiniteType S (C ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ S P)
      (Ideal.Quotient.mkₐ_surjective S P)
  have hinj : Function.Injective (algebraMap S (C ⧸ P)) := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    exact hP s ((Ideal.Quotient.eq_zero_iff_mem).1 hs)
  obtain ⟨e, he, h⟩ := exists_ne_zero_forall_prime_comap (S := S) (B := C ⧸ P) hinj
  refine ⟨e, he, fun 𝔭 h𝔭 he𝔭 => ?_⟩
  obtain ⟨Q, hQ, hQ𝔭⟩ := h 𝔭 h𝔭 he𝔭
  refine ⟨Q.comap (Ideal.Quotient.mk P), Ideal.comap_isPrime _ _, fun x hx => ?_, ?_⟩
  · rw [Ideal.mem_comap, (Ideal.Quotient.eq_zero_iff_mem).2 hx]
    exact Q.zero_mem
  · rw [Ideal.comap_comap]
    exact hQ𝔭

end KLOS.FibresB.Dense

end
