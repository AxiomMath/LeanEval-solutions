module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group

/-!
# Extraspecial calculus: normal forms in a central extension of an elementary abelian 2-group

Generators `s : Fin n → G`, a central involution `z`, `s i * s j = z^{g i j} * s j * s i`,
`s i * s i = z^{q i}`.  The normal form of `a : Fin n → Bool` along an index list `l` is
`σ l a = ∏_{j ∈ l, a j} s j`.  `sig_mul`: `σ l a * σ l a' = σ l (a ⊕ a') * z^{β l a a'}` with the
explicit cocycle `β`.
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local.XCalc

variable {G : Type*} [Group G] {n : ℕ}

/-- `z^b` -/
@[expose] def zb (z : G) (b : Bool) : G := if b then z else 1

/-- the normal-form product along `l` -/
@[expose] def sig (s : Fin n → G) (l : List (Fin n)) (a : Fin n → Bool) : G :=
  (l.map fun j => if a j then s j else 1).prod

/-- `⊕_{i ∈ l} (a i ∧ g i j)`: the pairing of `σ l a` with `s j` -/
@[expose] def cross (g : Fin n → Fin n → Bool) (l : List (Fin n)) (a : Fin n → Bool) (j : Fin n) :
    Bool :=
  l.foldr (fun i acc => xor (a i && g i j) acc) false

/-- the cocycle -/
@[expose] def beta (g : Fin n → Fin n → Bool) (q : Fin n → Bool) :
    List (Fin n) → (Fin n → Bool) → (Fin n → Bool) → Bool
  | [], _, _ => false
  | j :: l, a, a' => xor (a j && a' j && q j) (xor (a' j && cross g l a j) (beta g q l a a'))

variable (s : Fin n → G) (z : G) (g : Fin n → Fin n → Bool) (q : Fin n → Bool)

omit [Group G] in
theorem zb_false {G : Type*} [Group G] (z : G) : zb z false = 1 := rfl

theorem sig_cons (j : Fin n) (l : List (Fin n)) (a : Fin n → Bool) :
    sig s (j :: l) a = (if a j then s j else 1) * sig s l a := rfl

section
variable (hz2 : z * z = 1) (hzc : ∀ j, z * s j = s j * z)
  (hg : ∀ i j, s i * s j = s j * s i * zb z (g i j)) (hq : ∀ j, s j * s j = zb z (q j))
include hz2 hzc hg hq

theorem zb_comm_s (b : Bool) (j : Fin n) : zb z b * s j = s j * zb z b := by
  cases b
  · simp [zb]
  · simp [zb, hzc]

theorem zb_comm_sig (b : Bool) (l : List (Fin n)) (a : Fin n → Bool) :
    zb z b * sig s l a = sig s l a * zb z b := by
  induction l with
  | nil => simp [sig]
  | cons j l ih =>
    simp only [sig, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc]
    split_ifs
    · rw [zb_comm_s s z g q hz2 hzc hg hq, mul_assoc, ih, ← mul_assoc]
    · rw [one_mul, mul_one, ih]

theorem zb_xor (b c : Bool) : zb z (xor b c) = zb z b * zb z c := by
  cases b <;> cases c <;> simp [zb, hz2]

theorem sig_mul_s (l : List (Fin n)) (a : Fin n → Bool) (j : Fin n) :
    sig s l a * s j = s j * sig s l a * zb z (cross g l a j) := by
  induction l with
  | nil => simp [sig, cross, zb]
  | cons i l ih =>
    have e : cross g (i :: l) a j = xor (a i && g i j) (cross g l a j) := rfl
    rw [e, sig_cons, zb_xor s z g q hz2 hzc hg hq]
    have hc := zb_comm_sig s z g q hz2 hzc hg hq (g i j) l a
    cases ha : a i
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_xor, one_mul]
      rw [ih, zb_false, one_mul]
    · simp only [↓reduceIte, Bool.true_and]
      calc s i * sig s l a * s j = s i * (sig s l a * s j) := by group
        _ = s i * s j * sig s l a * zb z (cross g l a j) := by rw [ih]; group
        _ = s j * s i * (zb z (g i j) * sig s l a) * zb z (cross g l a j) := by rw [hg i j]; group
        _ = _ := by rw [hc]; group

theorem zb_comm (b c : Bool) : zb z b * zb z c = zb z c * zb z b := by
  cases b <;> cases c <;> simp [zb]

theorem sig_mul (l : List (Fin n)) (a a' : Fin n → Bool) :
    sig s l a * sig s l a' = sig s l (fun i => xor (a i) (a' i)) * zb z (beta g q l a a') := by
  induction l with
  | nil => simp [sig, beta, zb]
  | cons j l ih =>
    have e : beta g q (j :: l) a a' =
        xor (a j && a' j && q j) (xor (a' j && cross g l a j) (beta g q l a a')) := rfl
    rw [e, sig_cons, sig_cons, sig_cons, zb_xor s z g q hz2 hzc hg hq,
      zb_xor s z g q hz2 hzc hg hq]
    have hcs := fun b => zb_comm_sig s z g q hz2 hzc hg hq b l a'
    have hcQ := fun b => zb_comm_sig s z g q hz2 hzc hg hq b l (fun i => xor (a i) (a' i))
    have hms := sig_mul_s s z g q hz2 hzc hg hq l a j
    have hzz := zb_comm s z g q hz2 hzc hg hq
    cases ha : a j <;> cases ha' : a' j <;>
      simp only [ha, ha', Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and,
        Bool.and_false, Bool.and_true, Bool.false_xor, Bool.xor_false, Bool.true_xor,
        Bool.not_false, Bool.not_true, one_mul, mul_one, zb_false]
    · exact ih
    · -- `P (s_j P') = s_j Q z^c z^β`
      calc sig s l a * (s j * sig s l a') = (sig s l a * s j) * sig s l a' := by group
        _ = s j * sig s l a * (zb z (cross g l a j) * sig s l a') := by rw [hms]; group
        _ = s j * (sig s l a * sig s l a') * zb z (cross g l a j) := by rw [hcs]; group
        _ = _ := by rw [ih, mul_assoc, mul_assoc, hzz]; group
    · rw [mul_assoc, ih]; group
    · calc s j * sig s l a * (s j * sig s l a') = s j * (sig s l a * s j) * sig s l a' := by group
        _ = s j * s j * sig s l a * (zb z (cross g l a j) * sig s l a') := by rw [hms]; group
        _ = zb z (q j) * (sig s l a * sig s l a') * zb z (cross g l a j) := by
          rw [hcs, hq]; group
        _ = _ := by
          rw [ih, ← mul_assoc, hcQ]
          simp only [mul_assoc]
          rw [hzz (beta g q l a a') (cross g l a j)]

end

end CFSG.LeanEval.Ore.Sporadic.Local.XCalc
