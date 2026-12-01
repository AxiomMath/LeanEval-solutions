module

public import LeanEval.Ore.Lie.OmMinus2.Inst
public import LeanEval.Ore.Sporadic.CertKitOm.Pack

/-!
# Bitmask vectors and packed permutation codes (helpers for the instances)
-/

public section

namespace CFSG.LeanEval.Ore.OmM2

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

open Equiv CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb

/-- Bit position of a coordinate. -/
@[expose] def posIdx (m : ℕ) : Idx m → ℕ
  | .inl i => i.1
  | .inr (.inl i) => m + i.1
  | .inr (.inr r) => 2 * m + r.1

/-- The vector with the coordinates given by the bits of `c`. -/
@[expose] def vecOfMask (m c : ℕ) : V m := fun j => if c.testBit (posIdx m j) then 1 else 0

/-- Reduction of a natural number into `Fin n`. -/
@[expose] def ofNatFin (n : ℕ) (hn : 0 < n) (x : ℕ) : Fin n := ⟨x % n, Nat.mod_lt x hn⟩

theorem prep_of_fwd (n w P : ℕ) (hn : 0 < n) (αL : List ℕ)
    (h : ∀ x : Fin n, pg w (mask w) P x = αL.getD x.1 0 % n) (σ : Perm (Fin n))
    (hσ : ∀ i, σ i = ofNatFin n hn (αL.getD i.1 0)) : PRep n w P σ := by
  intro x
  rw [hσ x, h x]; rfl

theorem prep_of_inv (n w P : ℕ) (hn : 0 < n) (αL : List ℕ)
    (hlt : ∀ x : Fin n, pg w (mask w) P x < n)
    (hinv : ∀ x : Fin n, αL.getD (pg w (mask w) P x) 0 = x.1) (σ : Perm (Fin n))
    (hσ : ∀ i, σ (ofNatFin n hn (αL.getD i.1 0)) = i) : PRep n w P σ := by
  intro x
  have h1 := hσ ⟨pg w (mask w) P x, hlt x⟩
  have h2 : ofNatFin n hn (αL.getD (pg w (mask w) P x) 0) = x := by
    apply Fin.ext
    show αL.getD (pg w (mask w) P x) 0 % n = x.1
    rw [hinv x]; exact Nat.mod_eq_of_lt x.2
  simp only [h2] at h1
  exact (congrArg Fin.val h1).symm

end CFSG.LeanEval.Ore.OmM2
