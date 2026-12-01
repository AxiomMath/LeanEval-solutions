module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The quadratic character in a tower of finite fields

For a ring homomorphism `σ : κ →+* E` of finite fields with `#E = #κ ^ m` and `ringChar κ ≠ 2`,
`χ_E (σ a) = χ_κ(a) ^ m` (`quadraticChar_ringHom`).
-/

@[expose] public section

namespace ChowlaDraft

private lemma div_two_pow_succ (q Q : ℕ) (hq : Odd q) (hQ : Odd Q) :
    (q * Q) / 2 = q * (Q / 2) + q / 2 := by
  obtain ⟨a, rfl⟩ := hq
  obtain ⟨b, rfl⟩ := hQ
  have : (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 := by ring
  rw [this]
  have h1 : (2 * (2 * a * b + a + b) + 1) / 2 = 2 * a * b + a + b := by omega
  have h2 : (2 * b + 1) / 2 = b := by omega
  have h3 : (2 * a + 1) / 2 = a := by omega
  rw [h1, h2, h3]
  ring

/-- Core computation inside `E`. -/
private lemma pow_card_pow_div_two {E : Type*} [Field E] (q : ℕ) (hq : Odd q) (b : E)
    (hb : b ^ q = b) (hs : (b ^ (q / 2)) ^ 2 = 1) (m : ℕ) :
    b ^ ((q ^ m) / 2) = (b ^ (q / 2)) ^ m := by
  set s := b ^ (q / 2) with hsdef
  induction m with
  | zero => simp
  | succ m ih =>
    have hQ : Odd (q ^ m) := hq.pow
    rw [pow_succ, mul_comm, div_two_pow_succ q (q ^ m) hq hQ, pow_add, pow_mul, hb, ih, ← hsdef,
      pow_succ]

/-- **The quadratic character in a tower of finite fields.** -/
theorem quadraticChar_ringHom {κ E : Type*} [Field κ] [Fintype κ] [DecidableEq κ] [Field E]
    [Fintype E] [DecidableEq E] (σ : κ →+* E) (hκ : ringChar κ ≠ 2) (m : ℕ)
    (hm : Fintype.card E = Fintype.card κ ^ m) (a : κ) :
    quadraticChar E (σ a) = quadraticChar κ a ^ m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := Fintype.one_lt_card (α := E)
    simp [hm] at this
  have hE : ringChar E ≠ 2 := by
    have : ringChar E = ringChar κ := by
      haveI := ringChar.charP κ
      haveI : CharP E (ringChar κ) := charP_of_injective_ringHom σ.injective (ringChar κ)
      exact ringChar.eq E _
    rwa [this]
  by_cases ha : a = 0
  · simp [ha, hm0]
  have hb : σ a ≠ 0 := by simpa using ha
  have hodd : Odd (Fintype.card κ) := Nat.odd_iff.2 (FiniteField.odd_card_of_char_ne_two hκ)
  have hpow : (σ a) ^ Fintype.card κ = σ a := by
    rw [← map_pow, FiniteField.pow_card]
  have hs0 : (quadraticChar κ a : E) = (σ a) ^ (Fintype.card κ / 2) := by
    have := congrArg σ (quadraticChar_eq_pow_of_char_ne_two' hκ a)
    simpa using this
  have hsq : ((σ a) ^ (Fintype.card κ / 2)) ^ 2 = 1 := by
    rw [← hs0, ← Int.cast_pow, ← Int.cast_one]
    congr 1
    simpa using quadraticChar_sq_one ha
  have key := pow_card_pow_div_two (Fintype.card κ) hodd (σ a) hpow hsq m
  have hE' : (quadraticChar E (σ a) : E) = (σ a) ^ (Fintype.card E / 2) :=
    quadraticChar_eq_pow_of_char_ne_two' hE _
  rw [← hm] at key
  have hcast : (quadraticChar E (σ a) : E) = ((quadraticChar κ a ^ m : ℤ) : E) := by
    rw [hE', key, ← hs0]
    push_cast
    rfl
  have hz : ((quadraticChar κ a ^ m : ℤ)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simpa using congrArg (· ^ m) (quadraticChar_sq_one ha)
  have hw := quadraticChar_dichotomy hb
  have hne := Ring.neg_one_ne_one_of_char_ne_two hE
  rcases sq_eq_one_iff.1 hz with h1 | h1 <;> rcases hw with h2 | h2 <;> rw [h1] <;> rw [h2] <;>
    first | rfl | (exfalso; rw [h1, h2] at hcast; push_cast at hcast; first | exact hne hcast | exact hne hcast.symm)

end ChowlaDraft
