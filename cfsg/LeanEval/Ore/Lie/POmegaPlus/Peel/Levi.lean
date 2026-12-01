module

public import LeanEval.Ore.Lie.POmegaPlus.Peel.LeviTwo

/-!
# Levi lemma: the Levi part of an element of `Ω⁺_{2n+2}` with pivot `1` lies in `Ω⁺_{2n}`

`M = E(e₀,y) · E(f₀,w) · emb(g')` (`LeviDec.lean`), the Eichler factors lie in `Ω`, so `emb(g') ∈ Ω(n+1)`;
then `ψ(g') ∈ [O,O]` forces `g' ∈ [O,O]`: odd `q` by the spinor norm (`LeviOdd.lean`), even `q` by the
index-two argument (`LeviEven.lean`), both for target rank `n ≥ 3`; target rank `2` in `LeviTwo.lean`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

theorem levi_omega (n : ℕ) (K : Type) [Field K] [Finite K] (hn : 2 ≤ n)
    (hq : 2 * (n + 1) + 1 ≤ Nat.card K)
    (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) (hM : M ∈ StatedOmega (StatedQuadPlus (n + 1) K))
    (hp : (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1)
    (g' : GL (Fin n ⊕ Fin n) K)
    (hg' : (g' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      schurP n (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)) :
    g' ∈ StatedOmega (StatedQuadPlus n K) := by
  rcases Nat.eq_or_lt_of_le hn with h2 | h3
  · subst h2
    exact levi_omega_of_key 2 (by omega) (fun h hh => levi_key_two (by omega) h hh) M hM hp g' hg'
  · exact levi_omega_of_key n (by omega) (fun h hh => levi_key_ge3 (by omega) h hh) M hM hp g' hg'

end CFSG.LeanEval.Ore
