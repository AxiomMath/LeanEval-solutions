module

public import LeanEval.Ore.Lie.POmegaPlus.Peel.LeviMain
public import LeanEval.Ore.Lie.POmegaPlus.Two.Key

/-!
# Levi lemma for target rank `2` (`Ω⁺₄`)

`Ω⁺₄ = Nsub = {X ↦ aXb : a,b ∈ SL₂}` (`Two/Tens.lean`), `O⁺₄ = Nsub · ⟨τ, t_ν⟩` (`Two/Cosets.lean`);
odd `q`: `Φ(τ) = (-1,1)`, `Φ(t_ν) = (1,[ν])`; even `q`: `ψ(τ)` is a reflection, not in `Ω⁺₆`.
-/

public section

namespace CFSG.LeanEval.Ore

variable {K : Type} [Field K]

/-- Target rank `2`: `ψ(h) ∈ Ω⁺₆ ⇒ h ∈ Ω⁺₄` (field of size `≥ 3`). -/
theorem levi_key_two [Finite K] (hq : 3 ≤ Nat.card K) (h : OGP 2 K)
    (hh : psiP 2 h ∈ commutator (OGP (2 + 1) K)) : h ∈ commutator (OGP 2 K) := by
  by_cases h2 : (2 : K) = 0
  · haveI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by exact_mod_cast h2)
    exact levi_key_two_even hq h hh
  · haveI : Invertible (2 : K) := invertibleOfNonzero h2
    exact levi_key_two_odd hq h hh

end CFSG.LeanEval.Ore
