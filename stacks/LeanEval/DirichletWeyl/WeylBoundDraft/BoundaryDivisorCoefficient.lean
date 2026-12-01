module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryPartialFourierDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaDivisorCoefficients

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryDivisorCoefficient
open Complex BinaryThetaDivisorCoefficients

/-- The arithmetic factor in the nonzero completed-column Fourier coefficient.
Both signs and every bad-prime divisor are retained. -/
def value (q : ℕ) [NeZero q] (K : ZMod q → ZMod q → ℂ) (s : ℂ)
    (n : ℤ) (hn : n ≠ 0) : ℂ :=
  ∑ c ∈ divisors (n*(q:ℤ)) (mul_ne_zero hn (by exact_mod_cast NeZero.ne q)),
    (↑|c| : ℂ)^(1-2*s) *
      BoundaryPartialFourier.value q K (c : ZMod q) (-(n*(q:ℤ)/c) : ZMod q)

lemma fourier_smul (q : ℕ) [NeZero q] (z : ℂ) (K : ZMod q → ZMod q → ℂ)
    (c k : ZMod q) :
    BoundaryPartialFourier.value q (fun c d => z * K c d) c k =
      z * BoundaryPartialFourier.value q K c k := by
  simp only [BoundaryPartialFourier.value, mul_assoc, ← Finset.mul_sum]
  ring

/-- The exact signed divisor coefficient is a complex linear functional of the finite row. -/
def linearMap (q : ℕ) [NeZero q] (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    (ZMod q × ZMod q → ℂ) →ₗ[ℂ] ℂ where
  toFun K := value q (fun c d => K (c,d)) s n hn
  map_add' K L := by
    simp only [value, Pi.add_apply, BoundaryPartialFourierDecomposition.add,
      mul_add, Finset.sum_add_distrib]
  map_smul' z K := by
    simp only [value, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, fourier_smul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring

lemma linearMap_apply (q : ℕ) [NeZero q] (s : ℂ) (n : ℤ) (hn : n ≠ 0)
    (K : ZMod q × ZMod q → ℂ) :
    linearMap q s n hn K = value q (fun c d => K (c,d)) s n hn := rfl

end DirichletWeylBound.BoundaryDivisorCoefficient
