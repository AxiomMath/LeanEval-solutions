module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.DivisorDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue

set_option maxSynthPendingDepth 3

/-!
# Auxiliary divisor lemmas for `HPFamily`: ampleness is invariant under positive linear similarity
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HPL

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem ord_pow' {g : X.functionField} (hg : g ≠ 0) (n : ℕ) (x : X) :
    X.ord (g ^ n) x = n * X.ord g x := by
  induction n with
  | zero => simp [ord_one]
  | succ n ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero _ hg) hg, ih]
    push_cast; ring

/-- If `n D ~ m H'` with `n, m ≥ 1` and `H'` is an ample `ℚ`-Cartier divisor, so is `D`. -/
theorem isAmpleDiv_of_linEquiv {D H' : Div X} (hH : IsAmpleDiv H') {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) (hlin : LinEquiv X (n • D) (m • H')) : IsAmpleDiv D := by
  obtain ⟨h, hh0, hh⟩ := hlin
  intro x
  obtain ⟨N, hN, f, hf0, hfeff, U, hU, hxU, hUeq⟩ := hH x
  have hfN : f ^ m * (h ^ N)⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hf0) (inv_ne_zero (pow_ne_zero _ hh0))
  have key : ∀ y : CodimOne X, divisorOf (f ^ m * (h ^ N)⁻¹) y + (N * n) • D y =
      (m : ℤ) * (divisorOf f y + N • H' y) := by
    intro y
    have hy : X.ord h y.1 = n * D y - m * H' y := by
      have := hh y
      simpa [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] using this
    simp only [divisorOf, Scheme.ord_mul (pow_ne_zero _ hf0) (inv_ne_zero (pow_ne_zero _ hh0)),
      ord_inv (pow_ne_zero _ hh0), ord_pow' hf0, ord_pow' hh0, nsmul_eq_mul]
    push_cast
    nlinarith
  refine ⟨N * n, Nat.mul_pos hN hn, f ^ m * (h ^ N)⁻¹, hfN, ?_, U, hU, hxU, ?_⟩
  · intro y
    have := key y
    simp only [Pi.add_apply, Pi.smul_apply] at this ⊢
    rw [Pi.zero_apply]
    have h0 := hfeff y
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at h0
    rw [this]
    positivity
  · have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    have hsupp : Function.support (divisorOf (f ^ m * (h ^ N)⁻¹) + (N * n) • D) =
        Function.support (divisorOf f + N • H') := by
      ext y
      simp only [Function.mem_support]
      have := key y
      simp only [Pi.add_apply, Pi.smul_apply] at this ⊢
      rw [this]
      simp [hm0]
      omega
    rw [hUeq]
    unfold Div.supp
    rw [hsupp]

end KLOS.HPL

end
