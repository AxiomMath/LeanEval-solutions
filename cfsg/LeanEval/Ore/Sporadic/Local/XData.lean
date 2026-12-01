module

public import LeanEval.Ore.Sporadic.Local.XCalcN
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-!
# Extraspecial data of a group `H = ⟨gH⟩` normalising `E` (interface for route R3 (ii))

`XData`: `E` with central involution `z`, generators `s` (pairing `g`, squares `q`), the normal form
(`hnf`), and the exact action of the generators `gH k` and their inverses on `E` (`img`, `imgInv`).
Signed words in `gH` act on the model through `actSW` (`valN_actSW`).
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local.XCalc

/-- the interface data -/
structure XData (G : Type*) [Group G] (n m : ℕ) where
  E : Subgroup G
  z : G
  s : Fin n → G
  gH : Fin m → G
  g : Fin n → Fin n → Bool
  q : Fin n → Bool
  img : Fin m → Fin n → ℕ × Bool
  imgInv : Fin m → Fin n → ℕ × Bool
  hz2 : z * z = 1
  hz1 : z ≠ 1
  hzE : z ∈ E
  hsE : ∀ j, s j ∈ E
  hzc : ∀ j, z * s j = s j * z
  hg : ∀ i j, s i * s j = s j * s i * zb z (g i j)
  hq : ∀ j, s j * s j = zb z (q j)
  hnf : ∀ e ∈ E, ∃ p : ℕ × Bool, e = valN s z p
  hgz : ∀ k, gH k * z = z * gH k
  himg : ∀ k j, gH k * s j * (gH k)⁻¹ = valN s z (img k j)
  himgInv : ∀ k j, (gH k)⁻¹ * s j * gH k = valN s z (imgInv k j)

/-- signed words: `(k, true)` is `(gH k)⁻¹` -/
abbrev SW (m : ℕ) := List (Fin m × Bool)

/-- the model of conjugation by a signed word, from the tables alone -/
@[expose] def actSWT {n m : ℕ} (g : Fin n → Fin n → Bool) (q : Fin n → Bool)
    (img imgInv : Fin m → Fin n → ℕ × Bool) (w : SW m) (p : ℕ × Bool) : ℕ × Bool :=
  w.foldr (fun x acc => actN g q (if x.2 then imgInv x.1 else img x.1) acc) p

variable {G : Type*} [Group G] {n m : ℕ} (D : XData G n m)

namespace XData

@[expose] def letter (x : Fin m × Bool) : G := if x.2 then (D.gH x.1)⁻¹ else D.gH x.1

@[expose] def eval (w : SW m) : G := (w.map D.letter).prod

@[expose] def invSW (w : SW m) : SW m := w.reverse.map fun x => (x.1, !x.2)

/-- the model of conjugation by a signed word -/
@[expose] def actSW (w : SW m) (p : ℕ × Bool) : ℕ × Bool := actSWT D.g D.q D.img D.imgInv w p

@[expose] def val (p : ℕ × Bool) : G := valN D.s D.z p

theorem eval_append (w w' : SW m) : D.eval (w ++ w') = D.eval w * D.eval w' := by
  simp [eval, List.map_append, List.prod_append]

theorem eval_invSW (w : SW m) : D.eval (invSW w) = (D.eval w)⁻¹ := by
  induction w with
  | nil => simp [eval, invSW]
  | cons x w ih =>
    simp only [invSW, List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [eval_append, ih]
    simp only [eval, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one,
      mul_inv_rev, letter]
    cases x.2 <;> simp

theorem letter_conj (x : Fin m × Bool) (p : ℕ × Bool) :
    D.letter x * D.val p * (D.letter x)⁻¹ =
      D.val (actN D.g D.q (if x.2 then D.imgInv x.1 else D.img x.1) p) := by
  simp only [letter, val]
  cases x.2
  · exact valN_act D.s D.z D.g D.q D.hz2 D.hzc D.hg D.hq (D.hgz x.1) _ (D.himg x.1) p
  · simp only [if_true]
    refine valN_act D.s D.z D.g D.q D.hz2 D.hzc D.hg D.hq ?_ _ (fun j => ?_) p
    · have := D.hgz x.1
      calc (D.gH x.1)⁻¹ * D.z = (D.gH x.1)⁻¹ * (D.z * D.gH x.1) * (D.gH x.1)⁻¹ := by group
        _ = D.z * (D.gH x.1)⁻¹ := by rw [← this]; group
    · rw [inv_inv]; exact D.himgInv x.1 j

theorem val_actSW (w : SW m) (p : ℕ × Bool) :
    D.eval w * D.val p * (D.eval w)⁻¹ = D.val (D.actSW w p) := by
  induction w with
  | nil => simp [eval, actSW, actSWT]
  | cons x w ih =>
    simp only [eval, List.map_cons, List.prod_cons, actSW, actSWT, List.foldr_cons] at ih ⊢
    rw [← letter_conj, ← ih]
    group

theorem val_mul (p p' : ℕ × Bool) : D.val p * D.val p' = D.val (mulN D.g D.q p p') :=
  valN_mul D.s D.z D.g D.q D.hz2 D.hzc D.hg D.hq p p'

theorem val_inv (p : ℕ × Bool) : (D.val p)⁻¹ = D.val (invN D.g D.q p) :=
  valN_inv D.s D.z D.g D.q D.hz2 D.hzc D.hg D.hq p

theorem val_zero (b : Bool) : D.val (0, b) = zb D.z b :=
  valN_zero D.s D.z D.g D.q D.hz2 D.hzc D.hg D.hq b

end XData

end CFSG.LeanEval.Ore.Sporadic.Local.XCalc
