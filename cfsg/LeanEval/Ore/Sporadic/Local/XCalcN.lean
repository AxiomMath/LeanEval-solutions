module

public import LeanEval.Ore.Sporadic.Local.XCalc
public import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group

/-!
# Extraspecial calculus on bitmasks, and the exact action of generators

Model elements `p : ℕ × Bool` (a bitmask of `Fin n` and a `Z`-bit), `valN p = σ (bits p.1) · z^{p.2}`.
`mulN` is the model product (`valN_mul`); `actN img` is the model of conjugation by an element `h` whose
action on the generators is `h s_j h⁻¹ = valN (img j)` (`valN_act`).  Everything is computable by the
kernel (`Nat.xor`, `Nat.testBit`).
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local.XCalc

variable {G : Type*} [Group G] {n m : ℕ}

/-- the bits of a mask -/
@[expose] def bits (a : ℕ) : Fin n → Bool := fun i => a.testBit i

variable (s : Fin n → G) (z : G) (g : Fin n → Fin n → Bool) (q : Fin n → Bool)

/-- the value of a model element -/
@[expose] def valN (p : ℕ × Bool) : G := sig s (List.finRange n) (bits p.1) * zb z p.2

/-- the model product -/
@[expose] def mulN (p p' : ℕ × Bool) : ℕ × Bool :=
  (p.1 ^^^ p'.1, xor (xor p.2 p'.2) (beta g q (List.finRange n) (bits p.1) (bits p'.1)))

/-- the model of conjugation by `h`, from `h s_j h⁻¹ = valN (img j)` -/
@[expose] def actN (img : Fin n → ℕ × Bool) (p : ℕ × Bool) : ℕ × Bool :=
  (List.finRange n).foldl (fun acc j => if bits p.1 j then mulN g q acc (img j) else acc) (0, p.2)

/-- the model inverse -/
@[expose] def invN (p : ℕ × Bool) : ℕ × Bool :=
  (p.1, xor p.2 (beta g q (List.finRange n) (bits p.1) (bits p.1)))

/-- the model of conjugation by a word `w = [k₁, …, k_L]` (the element `h k₁ ⋯ h k_L`) -/
@[expose] def actW (img : Fin m → Fin n → ℕ × Bool) (w : List (Fin m)) (p : ℕ × Bool) : ℕ × Bool :=
  w.foldr (fun k acc => actN g q (img k) acc) p

section
variable (hz2 : z * z = 1) (hzc : ∀ j, z * s j = s j * z)
  (hg : ∀ i j, s i * s j = s j * s i * zb z (g i j)) (hq : ∀ j, s j * s j = zb z (q j))
include hz2 hzc hg hq

theorem bits_xor (a a' : ℕ) : (bits (a ^^^ a') : Fin n → Bool) = fun i => xor (bits a i) (bits a' i) := by
  funext i; simp [bits, Nat.testBit_xor]

theorem valN_mul (p p' : ℕ × Bool) : valN s z p * valN s z p' = valN s z (mulN g q p p') := by
  simp only [valN, mulN]
  rw [bits_xor s z g q hz2 hzc hg hq, zb_xor s z g q hz2 hzc hg hq,
    zb_xor s z g q hz2 hzc hg hq]
  have h1 := zb_comm_sig s z g q hz2 hzc hg hq p.2 (List.finRange n) (bits p'.1)
  have h2 := sig_mul s z g q hz2 hzc hg hq (List.finRange n) (bits p.1) (bits p'.1)
  have hzz := zb_comm s z g q hz2 hzc hg hq
  calc sig s (List.finRange n) (bits p.1) * zb z p.2 * (sig s (List.finRange n) (bits p'.1) * zb z p'.2)
      = sig s (List.finRange n) (bits p.1) * (zb z p.2 * sig s (List.finRange n) (bits p'.1)) *
          zb z p'.2 := by group
    _ = sig s (List.finRange n) (fun i => xor (bits p.1 i) (bits p'.1 i)) *
          zb z (beta g q (List.finRange n) (bits p.1) (bits p'.1)) * zb z p.2 * zb z p'.2 := by
        rw [h1]; simp only [← mul_assoc]; rw [h2]
    _ = _ := by
        simp only [mul_assoc]
        congr 1
        rw [← mul_assoc, hzz _ p.2, mul_assoc, hzz _ p'.2]

theorem valN_zero (b : Bool) : valN s z (0, b) = zb z b := by
  simp only [valN]
  have : sig s (List.finRange n) (bits 0) = 1 := by
    simp only [sig, bits, Nat.zero_testBit]
    simp
  rw [this, one_mul]


theorem zb_comm_valN (b : Bool) (p : ℕ × Bool) : zb z b * valN s z p = valN s z p * zb z b := by
  simp only [valN]
  rw [← mul_assoc, zb_comm_sig s z g q hz2 hzc hg hq, mul_assoc, zb_comm s z g q hz2 hzc hg hq,
    ← mul_assoc]

theorem valN_foldl (img : Fin n → ℕ × Bool) (a : ℕ) :
    ∀ (l : List (Fin n)) (acc : ℕ × Bool),
      valN s z (l.foldl (fun acc j => if bits a j then mulN g q acc (img j) else acc) acc) =
        valN s z acc * (l.map fun j => if bits a j then valN s z (img j) else 1).prod := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons j l ih =>
    intro acc
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, ← mul_assoc]
    congr 1
    split_ifs
    · rw [valN_mul s z g q hz2 hzc hg hq]
    · rw [mul_one]

theorem valN_act {h : G} (hgz : h * z = z * h) (img : Fin n → ℕ × Bool)
    (himg : ∀ j, h * s j * h⁻¹ = valN s z (img j)) (p : ℕ × Bool) :
    h * valN s z p * h⁻¹ = valN s z (actN g q img p) := by
  simp only [actN]
  rw [valN_foldl s z g q hz2 hzc hg hq, valN_zero s z g q hz2 hzc hg hq]
  have hconj : ∀ x : G, h * x * h⁻¹ = MulAut.conj h x := fun x => rfl
  have hzb : h * zb z p.2 * h⁻¹ = zb z p.2 := by
    cases p.2
    · simp [zb]
    · simp only [zb, if_true]; rw [hgz]; group
  simp only [valN, sig]
  rw [show h * ((List.map (fun j => if bits p.1 j then s j else 1) (List.finRange n)).prod *
      zb z p.2) * h⁻¹ = (h * (List.map (fun j => if bits p.1 j then s j else 1)
        (List.finRange n)).prod * h⁻¹) * (h * zb z p.2 * h⁻¹) by group, hzb, hconj, map_list_prod,
    List.map_map]
  have hfun : (⇑(MulAut.conj h) ∘ fun j => if bits p.1 j then s j else 1) =
      fun j => if bits p.1 j then valN s z (img j) else 1 := by
    funext j
    simp only [Function.comp_apply]
    split_ifs
    · rw [← hconj, himg]
    · simp
  rw [hfun]
  refine (Commute.list_prod_right _ _ fun x hx => ?_).eq.symm
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact zb_comm_valN s z g q hz2 hzc hg hq p.2 (img j)
  · exact Commute.one_right _


theorem valN_inv (p : ℕ × Bool) : (valN s z p)⁻¹ = valN s z (invN g q p) := by
  rw [inv_eq_iff_mul_eq_one, valN_mul s z g q hz2 hzc hg hq]
  simp only [mulN, invN, Nat.xor_self]
  rw [show xor (xor p.2 (xor p.2 (beta g q (List.finRange n) (bits p.1) (bits p.1))))
      (beta g q (List.finRange n) (bits p.1) (bits p.1)) = false by
    cases p.2 <;> cases beta g q (List.finRange n) (bits p.1) (bits p.1) <;> rfl]
  rw [valN_zero s z g q hz2 hzc hg hq]; rfl

theorem valN_actW (gH : Fin m → G) (hgz : ∀ k, gH k * z = z * gH k) (img : Fin m → Fin n → ℕ × Bool)
    (himg : ∀ k j, gH k * s j * (gH k)⁻¹ = valN s z (img k j)) (w : List (Fin m)) (p : ℕ × Bool) :
    (w.map gH).prod * valN s z p * ((w.map gH).prod)⁻¹ = valN s z (actW g q img w p) := by
  induction w with
  | nil => simp [actW]
  | cons k w ih =>
    simp only [List.map_cons, List.prod_cons, actW, List.foldr_cons] at ih ⊢
    rw [← valN_act s z g q hz2 hzc hg hq (hgz k) (img k) (himg k), ← ih]
    group

end

end CFSG.LeanEval.Ore.Sporadic.Local.XCalc
