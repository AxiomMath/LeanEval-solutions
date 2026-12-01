module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.PairLemmas
public import LeanEval.Ore.Sporadic.MLoc.BigPair.G19Cent

/-!
# Pairs `(19, q)` for `q ≥ 7` via the GW-light lemma
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

/-- the hypotheses of `no_large_prime_in_centralizer` for `y` of order `19` -/
@[expose] def G19Inputs (M : Type) [Group M] [Finite M] : Prop :=
  (¬ 19 ^ 2 ∣ Nat.card M) ∧
  (∀ {y : M}, orderOf y = 19 →
    (∀ s : M, orderOf s = 2 → s * y = y * s →
      Nat.card (Subgroup.centralizer {s} ⊓ Subgroup.centralizer {y} : Subgroup M) ≤ 4 * 19) ∧
    (∀ s t : M, orderOf s = 2 → s * y = y * s → IsConj s t → orderOf (s * t) ≤ 6) ∧
    (∃ s : M, orderOf s = 2 ∧ s * y = y * s))

theorem pair_19 {M : Type} [Group M] [Finite M] (h : G19Inputs M) {q : ℕ} (hq : q.Prime)
    (hq7 : 7 ≤ q) (hq19 : q ≠ 19) {g : M}
    (h19 : 19 ∣ orderOf g) (hqg : q ∣ orderOf g) : False := by
  obtain ⟨y, z, hy, hz, hyz⟩ := exists_yz h19 hqg
  obtain ⟨hpp, hh⟩ := h
  obtain ⟨hc, h2, hi⟩ := hh hy
  exact no_large_prime_in_centralizer (by norm_num) (by norm_num) hy hpp hc h2 hi hyz.symm.eq hq hq7
    hq19 hz

end CFSG.LeanEval.Ore.M.BigPair
