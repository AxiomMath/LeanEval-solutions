module

public import LeanEval.Ore.Sporadic.Fi24Big.Third
public import LeanEval.Ore.Sporadic.Fi24Big.RangeOK


/-!
# Fi24' third point: the Boolean (kernel) forms of the three `ThirdChk` fields
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.KC.Enum

/-- node `k` of the level-1 tree (`k = 0` is trivially true) -/
@[expose] noncomputable def chkNodeT (k : Nat) : Bool :=
  Nat.beq k 0 || Nat.beq (T0r (PTf 1 k)) (Ltf (Nat.land (PLf 1 k) 31)
    (T0r (PTf 1 (Nat.shiftRight (PLf 1 k) 5))))

@[expose] noncomputable def chkOutT (r : Nat) : Bool := inO1b r || Nat.beq (T0r r) r

@[expose] noncomputable def chkFixT (p : Nat) : Bool :=
  Nat.beq p 0 || Nat.beq p 1 || Nat.beq p (T0r 1) || L2.any (fun l => !(Nat.beq (Ltf l p) p))

theorem nodes_of (h : ∀ k < 275264, chkNodeT k = true) :
    ∀ k < 275264, 0 < k →
      T0r (PTf 1 k) = Ltf (Nat.land (PLf 1 k) 31) (T0r (PTf 1 (Nat.shiftRight (PLf 1 k) 5))) := by
  intro k hk hk0
  have := h k hk
  unfold chkNodeT at this
  simp only [Bool.or_eq_true, Nat.beq_eq] at this
  rcases this with h1 | h1
  · omega
  · exact h1

theorem out_of (h : ∀ r < 306936, chkOutT r = true) :
    ∀ r < 306936, inO1b r = true ∨ T0r r = r := by
  intro r hr
  have := h r hr
  unfold chkOutT at this
  simp only [Bool.or_eq_true, Nat.beq_eq] at this
  exact this

theorem fix_of (h : ∀ p < 306936, chkFixT p = true) :
    ∀ p < 306936, p = 0 ∨ p = 1 ∨ p = T0r 1 ∨ ∃ l ∈ L2, Ltf l p ≠ p := by
  intro p hp
  have := h p hp
  unfold chkFixT at this
  simp only [Bool.or_eq_true, Nat.beq_eq, List.any_eq_true, Bool.not_eq_true'] at this
  rcases this with ((h1 | h1) | h1) | ⟨l, hl, hne⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · refine Or.inr (Or.inr (Or.inr ⟨l, hl, ?_⟩))
    intro heq
    rw [heq, Nat.beq_refl] at hne
    exact absurd hne (by simp)

end CFSG.LeanEval.Ore.Fi24S
