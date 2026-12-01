module

public import LeanEval.Ore.Sporadic.HNCls.Basic
public import LeanEval.Ore.Sporadic.HNCls.Data

/-!
# Fixed points of a power of a word

The representatives are `base^k` with `k` coprime to the order of `base` (Galois twins), so they have the same fixed
points as `base`, whose word has at most 40 letters (the range of FixKit).
-/

public section

namespace CFSG.LeanEval.Ore.HNCls

open CFSG.Sporadic.HNSchreier _root_.Ore.HNFix

theorem wordPerm_append (u v : List ℕ) : wordPerm (u ++ v) = wordPerm u * wordPerm v := by
  unfold wordPerm; rw [List.map_append, List.prod_append]

theorem wordPerm_replicate (w : List ℕ) (k : ℕ) :
    wordPerm (List.replicate k w).flatten = wordPerm w ^ k := by
  induction k with
  | zero => simp [wordPerm]
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, wordPerm_append, ih, pow_succ']

theorem fixed_pow_iff {α : Type*} (σ : Equiv.Perm α) (n k : ℕ) (hσ : σ ^ n = 1) (hk : Nat.Coprime k n)
    (x : α) : (σ ^ k) x = x ↔ σ x = x := by
  constructor
  · intro h
    have hb : (1 : ℤ) = k * Nat.gcdA k n + n * Nat.gcdB k n := by
      have := Nat.gcd_eq_gcd_ab k n
      rw [hk] at this; exact_mod_cast this
    have h1 : σ ^ ((n : ℤ) * Nat.gcdB k n) = 1 := by
      rw [zpow_mul, zpow_natCast, hσ, one_zpow]
    have h2 : σ ^ ((k : ℤ) * Nat.gcdA k n) = (σ ^ k) ^ (Nat.gcdA k n) := by
      rw [zpow_mul, zpow_natCast]
    have e : σ = (σ ^ k) ^ (Nat.gcdA k n) := by
      calc σ = σ ^ (1 : ℤ) := (zpow_one σ).symm
        _ = σ ^ ((k : ℤ) * Nat.gcdA k n + n * Nat.gcdB k n) := by rw [← hb]
        _ = (σ ^ k) ^ (Nat.gcdA k n) := by rw [zpow_add, h1, mul_one, h2]
    rw [e]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h _
  · intro h
    have : ∀ j : ℕ, (σ ^ j) x = x := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ, Equiv.Perm.mul_apply, h, ih]
    exact this k

/-- viaBase: the representative is a coprime power of its base word. -/
@[expose] def viaBase (i : Fin 54) : Bool := Nat.gcd (rwK i) (ordTabC i) == 1

/-- The word whose fixed points are counted (≤ 40 letters, except for the power representative `2b`). -/
@[expose] def fixWord (i : Fin 54) : List ℕ := if viaBase i then rwBase i else repW i

theorem hfix_of_kit
    (hkit : ∀ i, Nat.card {x : X // wordPerm (fixWord i) x = x} = fixTabC i)
    (hbo : ∀ i, viaBase i = true → wordPerm (rwBase i) ^ ordTabC i = 1) (i : Fin 54) :
    Nat.card {x : X // wordPH (repW i) • x = x} = fixTabC i := by
  have h := hkit i
  by_cases hv : viaBase i = true
  · simp only [fixWord, hv, if_true] at h
    rw [← h]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    have hcop : Nat.Coprime (rwK i) (ordTabC i) := by simpa [viaBase] using hv
    have := fixed_pow_iff (wordPerm (rwBase i)) (ordTabC i) (rwK i) (hbo i hv) hcop x
    simp only [repW, wordPH, ph_smul, wordPerm_replicate]
    exact this
  · simp only [fixWord, hv] at h
    rw [← h]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => Iff.rfl)

end CFSG.LeanEval.Ore.HNCls
