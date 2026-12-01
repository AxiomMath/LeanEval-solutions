module

public import LeanEval.Ore.Sporadic.Local.XData
public import LeanEval.Ore.Sporadic.Local.ZStepRed
public import LeanEval.Ore.Sporadic.Local.L2Two
import Mathlib.Tactic.Group

/-!
# Route R3 (ii), one class: model checks ⇒ `c · E ⊆ commutatorSet G`

For signed words `x y` in the generators of `H`, `c = [x, y]`, the model checks (`decide +kernel`)
of `two_var` (preimages `pre`), of the `Z`-step (`f`, `u`, `eRed`/`aRed`) and the two witnesses
(`w₁`, `w₂`) give `∀ v ∈ E, c * v ∈ commutatorSet G` (`class_covered`).
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local.XCalc

variable {G : Type*} [Group G] {n m : ℕ} (D : XData G n m)

namespace XData

/-- the model commutator -/
@[expose] def commN (p p' : ℕ × Bool) : ℕ × Bool :=
  mulN D.g D.q (mulN D.g D.q (mulN D.g D.q p p') (invN D.g D.q p)) (invN D.g D.q p')

/-- the model of `Wt x y e₁ e₂`, from the tables -/
@[expose] def WtT (g : Fin n → Fin n → Bool) (q : Fin n → Bool) (img imgInv : Fin m → Fin n → ℕ × Bool)
    (x y : SW m) (p₁ p₂ : ℕ × Bool) : ℕ × Bool :=
  mulN g q
    (actSWT g q img imgInv (y ++ x)
      (mulN g q (mulN g q (actSWT g q img imgInv (invSW y) p₁) p₂) (invN g q p₁)))
    (actSWT g q img imgInv y (invN g q p₂))

/-- the model of `Wt x y e₁ e₂` -/
@[expose] def WtN (x y : SW m) (p₁ p₂ : ℕ × Bool) : ℕ × Bool := WtT D.g D.q D.img D.imgInv x y p₁ p₂

/-- the model of `∏_{a i} u i`, from the tables -/
@[expose] def uprodT (g : Fin n → Fin n → Bool) (q : Fin n → Bool) {k : ℕ} (u : Fin k → ℕ × Bool)
    (a : Fin k → Bool) : ℕ × Bool :=
  (List.finRange k).foldr (fun i acc => mulN g q (if a i then u i else (0, false)) acc) (0, false)

/-- the model of `∏_{a i} u i` -/
@[expose] def uprodN {k : ℕ} (u : Fin k → ℕ × Bool) (a : Fin k → Bool) : ℕ × Bool := uprodT D.g D.q u a

/-- `c = [x, y]` as a word -/
@[expose] def wordC (x y : SW m) : SW m := x ++ y ++ invSW x ++ invSW y

theorem val_Wt (x y : SW m) (p₁ p₂ : ℕ × Bool) :
    Wt (D.eval x) (D.eval y) (D.val p₁) (D.val p₂) = D.val (D.WtN x y p₁ p₂) := by
  have e : D.WtN x y p₁ p₂ = mulN D.g D.q (D.actSW (y ++ x) (mulN D.g D.q (mulN D.g D.q
      (D.actSW (invSW y) p₁) p₂) (invN D.g D.q p₁))) (D.actSW y (invN D.g D.q p₂)) := rfl
  rw [e]
  simp only [← D.val_mul, ← D.val_actSW, ← D.val_inv, D.eval_invSW, D.eval_append, Wt]
  group

theorem val_comm (p p' : ℕ × Bool) :
    D.val p * D.val p' * (D.val p)⁻¹ * (D.val p')⁻¹ = D.val (D.commN p p') := by
  simp only [commN, ← D.val_mul, ← D.val_inv]

theorem commN_fst (p p' : ℕ × Bool) : (D.commN p p').1 = 0 := by
  simp only [commN, mulN, invN]
  have h : ∀ a b : ℕ, a ^^^ b ^^^ a ^^^ b = 0 := fun a b => by
    rw [Nat.xor_assoc (a ^^^ b) a b, Nat.xor_self]
  exact h _ _

theorem eval_wordC (x y : SW m) :
    D.eval (wordC x y) = D.eval x * D.eval y * (D.eval x)⁻¹ * (D.eval y)⁻¹ := by
  simp only [wordC, D.eval_append, D.eval_invSW]

theorem zb_mem (b : Bool) : zb D.z b ∈ D.E := by
  cases b
  · exact D.E.one_mem
  · exact D.hzE

theorem val_mem (p : ℕ × Bool) : D.val p ∈ D.E := by
  refine D.E.mul_mem (prod_mem_E D.E _ fun x hx => ?_) (D.zb_mem _)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact D.hsE j
  · exact D.E.one_mem

theorem val_split (a : ℕ) (b : Bool) : D.val (a, b) = D.val (a, false) * zb D.z b := by
  simp [val, valN, zb]

theorem val_basis (j : Fin n) : D.val (2 ^ (j : ℕ), false) = D.s j := by
  simp only [val, valN, zb, Bool.false_eq_true, ↓reduceIte, mul_one, sig]
  have hb : (bits (2 ^ (j : ℕ)) : Fin n → Bool) = fun i => decide (i = j) := by
    funext i
    simp only [bits, Nat.testBit_two_pow]
    by_cases h : i = j
    · subst h; simp
    · simp only [h, decide_false, decide_eq_false_iff_not]
      exact fun h' => h (Fin.ext h'.symm)
  rw [hb]
  rw [show ((List.finRange n).map fun i => if decide (i = j) = true then D.s i else 1) =
      ((List.finRange n).map fun i => if i = j then D.s j else 1) from
    List.map_congr_left fun i _ => by by_cases h : i = j <;> simp [h],
    prod_map_single j (D.s j) _ (List.nodup_finRange n)]
  simp [List.mem_finRange]

theorem val_zero_false : D.val (0, false) = 1 := by rw [D.val_zero]; rfl

theorem val_uprodN {k : ℕ} (u : Fin k → ℕ × Bool) (a : Fin k → Bool) :
    D.val (D.uprodN u a) = uprod (fun i => D.val (u i)) a := by
  simp only [uprodN, uprodT, uprod]
  induction (List.finRange k) with
  | nil => simp [D.val_zero_false]
  | cons i l ih =>
    rw [List.foldr_cons, ← D.val_mul, ih, List.map_cons, List.prod_cons]
    congr 1
    split_ifs
    · rfl
    · exact D.val_zero_false

end XData

end CFSG.LeanEval.Ore.Sporadic.Local.XCalc
