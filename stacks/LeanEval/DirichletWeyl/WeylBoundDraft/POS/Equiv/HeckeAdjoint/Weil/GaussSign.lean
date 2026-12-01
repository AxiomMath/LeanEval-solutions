module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeTau
public import LeanEval.DirichletWeyl.WeylBoundDraft.Vendor.TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum

set_option maxSynthPendingDepth 3

/-!
# Sign of the quadratic Gauss sum

`gaussP p = √p` if `p ≡ 1 (4)` and `i √p` if `p ≡ 3 (4)`, for odd primes `p`.

Route: `Σ_x e(x²/p) = gaussP p` (counting square roots), then Gauss's evaluation of
`Σ_{r<N} e(r²/N)` obtained from the Jacobi theta function (Landsberg–Schaar; vendored from TauCeti
in `WeylBoundDraft/Vendor/TauCeti`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
namespace Weil

open Complex

variable (p : ℕ) [Fact p.Prime]

/-- `Σ_x e(x²/p) = G_p` (odd `p`). -/
lemma sum_stdAddChar_sq_eq_gaussP (hp2 : p ≠ 2) :
    ∑ x : ZMod p, (ZMod.stdAddChar (x ^ 2) : ℂ) = gaussP p := by
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h1 : ∀ f : ZMod p → ℂ, ∑ x : ZMod p, f (x ^ 2) =
      ∑ a : ZMod p, ((quadraticChar (ZMod p) a : ℤ) + 1 : ℂ) * f a := by
    intro f
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (ZMod p)) (fun x => x ^ 2) (fun x =>
        f (x ^ 2))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∀ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = a), f (x ^ 2) = f a := by
      intro x hx; rw [(Finset.mem_filter.1 hx).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have := quadraticChar_card_sqrts hF a
    congr 1
    have h2 : ((Finset.univ.filter (fun x : ZMod p => x ^ 2 = a)).card : ℤ) =
        (quadraticChar (ZMod p) a : ℤ) + 1 := by
      rw [← this]
      congr 2
      ext x; simp
    exact_mod_cast h2
  rw [h1 (fun a => (ZMod.stdAddChar a : ℂ))]
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  have h0 : ∑ a : ZMod p, (ZMod.stdAddChar a : ℂ) = 0 := by
    have := AddChar.sum_eq_zero_of_ne_one (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ))
      (by simpa using ZMod.isPrimitive_stdAddChar p (one_ne_zero (α := ZMod p)))
    simpa using this
  rw [h0, add_zero]
  rfl

/-- `Σ_{x : ZMod p} e(x²/p) = Σ_{r < p} exp(2πi r²/p)`. -/
lemma sum_stdAddChar_sq_eq_range :
    ∑ x : ZMod p, (ZMod.stdAddChar (x ^ 2) : ℂ) =
      ∑ r ∈ Finset.range p, cexp (2 * Real.pi * I * (r : ℂ) ^ 2 / p) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have key : ∀ x : ZMod p, (ZMod.stdAddChar (x ^ 2) : ℂ) =
      cexp (2 * Real.pi * I * ((x.val : ℕ) : ℂ) ^ 2 / p) := by
    intro x
    have : x ^ 2 = (((x.val : ℕ) ^ 2 : ℕ) : ZMod p) := by simp
    rw [this, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    push_cast; rfl
  simp only [key]
  subst hn
  rw [← Fin.sum_univ_eq_sum_range (fun r => cexp (2 * Real.pi * I * (r : ℂ) ^ 2 / ((n +
      1 : ℕ) : ℂ)))]
  rfl

/-- **Sign of the quadratic Gauss sum**, case `p ≡ 1 (4)`: `G_p = √p`. -/
lemma gaussP_eq_sqrt (hp : p % 4 = 1) : gaussP p = (Real.sqrt p : ℂ) := by
  have hp2 : p ≠ 2 := by omega
  rw [← sum_stdAddChar_sq_eq_gaussP p hp2, sum_stdAddChar_sq_eq_range,
    TauCeti.sum_range_cexp_two_pi_I_sq_div]
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 1 := ⟨p / 4, by omega⟩
  rw [hm, pow_succ, pow_mul, show (-I) ^ 4 = 1 by ring_nf; rw [I_pow_four], one_pow, one_mul]
  have : (1 + I) / 2 * (1 + -I) = 1 := by ring_nf; simp [I_sq]; ring
  rw [this, one_mul]

/-- **Sign of the quadratic Gauss sum**, case `p ≡ 3 (4)`: `G_p = i √p`. -/
lemma gaussP_eq_I_mul_sqrt (hp : p % 4 = 3) : gaussP p = I * (Real.sqrt p : ℂ) := by
  have hp2 : p ≠ 2 := by omega
  rw [← sum_stdAddChar_sq_eq_gaussP p hp2, sum_stdAddChar_sq_eq_range,
    TauCeti.sum_range_cexp_two_pi_I_sq_div]
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 3 := ⟨p / 4, by omega⟩
  rw [hm, pow_add, pow_mul, show (-I) ^ 4 = 1 by ring_nf; rw [I_pow_four], one_pow, one_mul]
  have : (1 + I) / 2 * (1 + (-I) ^ 3) = I := by
    rw [show (-I) ^ 3 = I by linear_combination (-I) * I_sq]
    linear_combination (1/2 : ℂ) * I_sq
  rw [← hm] at *
  rw [this]

/-- **Sign of the quadratic Gauss sum**. -/
theorem gaussP_sign (hp2 : p ≠ 2) :
    gaussP p = if p % 4 = 1 then (Real.sqrt p : ℂ) else I * (Real.sqrt p : ℂ) := by
  have hp := (Fact.out : p.Prime)
  have hodd := hp.eq_two_or_odd
  split_ifs with h
  · exact gaussP_eq_sqrt p h
  · exact gaussP_eq_I_mul_sqrt p (by omega)

end Weil
end DirichletWeylBound.POS.Equiv
