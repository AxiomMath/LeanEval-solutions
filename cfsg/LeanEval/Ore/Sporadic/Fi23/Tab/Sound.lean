module

public import LeanEval.Ore.Sporadic.Fi23.Tab.Defs

/-!
# Fi23 compact tables: soundness of the packed evaluators from table agreement
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23Tab

open CFSG.KC.Enum CFSG.KD.Fi23K CFSG.KC.Fi23K CFSG.KS.PEnum CFSG.LeanEval.Ore.Fi23S
  CFSG.Perm CFSG.Perm.Native

theorem chunk_sound {lo len : Nat} {f : Nat → Bool}
    (h : allN len (fun j => f (Nat.add lo j)) = true) :
    ∀ r, lo ≤ r → r < lo + len → f r = true := by
  intro r h1 h2
  have := CFSG.KS.Raw.Orb.allN_iff.1 h (r - lo) (by omega)
  have e : Nat.add lo (r - lo) = r := by change lo + (r - lo) = r; omega
  rwa [e] at this

theorem strictN_eq' (y : Nat) (k : Nat → Nat) : strictN y k = k y := by cases y <;> rfl

theorem nIf_true' (t e : Nat) : Bool.rec (motive := fun _ => Nat) e t true = t := rfl
theorem nIf_false' (t e : Nat) : Bool.rec (motive := fun _ => Nat) e t false = e := rfl

/-- letter table agreement -/
@[expose] def LTok : Prop := ∀ l < 24, ∀ x < 31671, LTf l x = LL l x

/-- parent/label table agreement -/
@[expose] def PLok (i : ℕ) : Prop := ∀ k < CNT i,
  Nat.shiftRight (PLf i k) 5 = r32 (PARJ i) k ∧ Nat.land (PLf i k) 31 = r32 (LABJ i) k

theorem tevR_succ (i f k x : ℕ) : tevR i (f + 1) k x =
    Bool.rec (motive := fun _ => Nat) (strictN (PLf i k) (fun e =>
        LTf (Nat.land e (nat_lit 31)) (tevR i f (Nat.shiftRight e (nat_lit 5)) x))) x
      (Nat.beq k (nat_lit 0)) := rfl

theorem tinvR_succ (i f k x : ℕ) : tinvR i (f + 1) k x =
    Bool.rec (motive := fun _ => Nat) (strictN (PLf i k) (fun e =>
        tinvR i f (Nat.shiftRight e (nat_lit 5))
          (LTf (Nat.xor (Nat.land e (nat_lit 31)) (nat_lit 1)) x))) x
      (Nat.beq k (nat_lit 0)) := rfl

theorem beq_zero_false {k : ℕ} (hk : k ≠ 0) : Nat.beq k 0 = false := by
  cases h : Nat.beq k 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h) hk

theorem tevR_eq {i : ℕ} (hi : i < 6) (hLT : LTok) (hPL : PLok i) :
    ∀ f k : ℕ, k < CNT i → ∀ x < 31671, tevR i f k x = tevF i f k x ∧ tevF i f k x < 31671 := by
  intro f
  induction f with
  | zero => intro k hk x hx; exact ⟨rfl, hx⟩
  | succ f ih =>
    intro k hk x hx
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨?_, ?_⟩
      · rw [tevR_succ]; simp [tevF]
      · simp [tevF]; exact hx
    · have hk0' : 0 < k := Nat.pos_of_ne_zero hk0
      obtain ⟨hp, hl, -⟩ := par_data hi hk hk0'
      have hpk : r32 (PARJ i) k < CNT i := by omega
      obtain ⟨h1, h2⟩ := hPL k hk
      obtain ⟨ih1, ih2⟩ := ih _ hpk x hx
      have hL := hLT _ hl _ ih2
      have e : tevF i (f + 1) k x = LL (r32 (LABJ i) k) (tevF i f (r32 (PARJ i) k) x) := by
        simp only [tevF, hk0, if_false]
      refine ⟨?_, ?_⟩
      · rw [tevR_succ, beq_zero_false hk0]
        show strictN _ _ = _
        rw [strictN_eq', h1, h2, ih1, e, hL]
      · rw [e]; exact LL_lt hl ih2

theorem invL_xor {l : ℕ} (hl : l < 24) : Nat.xor l 1 = invL l := by
  revert l; decide

theorem tinvR_eq {i : ℕ} (hi : i < 6) (hLT : LTok) (hPL : PLok i) :
    ∀ f k : ℕ, k < CNT i → ∀ x < 31671, tinvR i f k x = tinvF i f k x ∧ tinvF i f k x < 31671 := by
  intro f
  induction f with
  | zero => intro k hk x hx; exact ⟨rfl, hx⟩
  | succ f ih =>
    intro k hk x hx
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨?_, ?_⟩
      · rw [tinvR_succ]; simp [tinvF]
      · simp [tinvF]; exact hx
    · have hk0' : 0 < k := Nat.pos_of_ne_zero hk0
      obtain ⟨hp, hl, -⟩ := par_data hi hk hk0'
      have hpk : r32 (PARJ i) k < CNT i := by omega
      obtain ⟨h1, h2⟩ := hPL k hk
      have hil : invL (r32 (LABJ i) k) < 24 := invL_lt (s := 24) (by norm_num) hl
      have hx' : LL (invL (r32 (LABJ i) k)) x < 31671 := LL_lt hil hx
      obtain ⟨ih1, ih2⟩ := ih _ hpk _ hx'
      have e : tinvF i (f + 1) k x =
          tinvF i f (r32 (PARJ i) k) (LL (invL (r32 (LABJ i) k)) x) := by
        simp only [tinvF, hk0, if_false]
      refine ⟨?_, ?_⟩
      · rw [tinvR_succ, beq_zero_false hk0]
        show strictN _ _ = _
        rw [strictN_eq', h1, h2, invL_xor hl, hLT _ hil x hx, ih1, e]
      · rw [e]; exact ih2

end CFSG.LeanEval.Ore.Fi23Tab

end
