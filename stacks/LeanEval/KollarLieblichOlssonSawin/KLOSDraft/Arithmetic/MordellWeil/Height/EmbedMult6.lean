module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedMult1

set_option maxSynthPendingDepth 3

/-!
# Polynomial form with coefficients in a ring `R` (node `HT-3`, piece (b), step 6)

Variant of `exists_homogeneous_poly` where `s` generates `A a` over a coefficient ring `R` mapped into
the commutative ring `G` by `α`: every element of `A (n a)` is `P(s)` (`MvPolynomial.eval₂ α s P`)
for a polynomial `P ∈ R[T_i]` homogeneous of degree `n`.
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Height.EmbedMult

universe u v w

variable {G : Type u} [CommRing G]

/-- Variant of `exists_homogeneous_poly` with coefficients in `R`. -/
theorem exists_homogeneous_poly_alg {R : Type w} [CommRing R] (α : R →+* G) (A : ℕ → AddSubgroup G)
    (hA : ∀ i j (x y : G), x ∈ A i → y ∈ A j → x * y ∈ A (i + j))
    {σ : Type v} (s : σ → G) (a : ℕ)
    (hs : AddSubgroup.closure {z : G | ∃ (r : R) (i : σ), z = α r * s i} = A a)
    (h : ∀ n, 1 ≤ n → A ((n + 1) * a) ≤ Prod (A (n * a)) (A a)) :
    ∀ n, 1 ≤ n → ∀ x ∈ A (n * a), ∃ P : MvPolynomial σ R, P.IsHomogeneous n ∧
      MvPolynomial.eval₂ α s P = x := by
  let H : ℕ → AddSubgroup G := fun n =>
    { carrier := {x | ∃ P : MvPolynomial σ R, P.IsHomogeneous n ∧ MvPolynomial.eval₂ α s P = x}
      add_mem' := by
        rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
        exact ⟨P + Q, hP.add hQ, by rw [MvPolynomial.eval₂_add]⟩
      zero_mem' := ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, by simp⟩
      neg_mem' := by
        rintro _ ⟨P, hP, rfl⟩
        exact ⟨-P, hP.neg, by rw [MvPolynomial.eval₂_neg]⟩ }
  have base : A a ≤ H 1 := by
    rw [← hs]
    apply (AddSubgroup.closure_le _).2
    rintro _ ⟨r, i, rfl⟩
    refine ⟨MvPolynomial.C r * MvPolynomial.X i, MvPolynomial.isHomogeneous_C_mul_X _ _, ?_⟩
    simp
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro x hx
    rw [one_mul] at hx
    exact base hx
  | succ n hn ih =>
    intro x hx
    have : Prod (A (n * a)) (A a) ≤ H (n + 1) := by
      apply Prod_le_of_mul_mem
      intro u hu v hv
      obtain ⟨P, hP, rfl⟩ := ih u hu
      obtain ⟨Q, hQ, rfl⟩ := base hv
      exact ⟨P * Q, hP.mul hQ, by rw [MvPolynomial.eval₂_mul]⟩
    exact this (h n hn hx)

end KLOS.MordellWeil.Height.EmbedMult

end
