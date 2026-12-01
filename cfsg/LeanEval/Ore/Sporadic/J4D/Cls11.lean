module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring

/-!
# Generic `p = 11`: conjugacy classes of a Sylow subgroup `Q = ⟨x, y⟩` of extraspecial type

`z = [x, y]` central of order 11, `x^11 = y^11 = 1`.  Every `q ∈ ⟨x, y⟩` is `x^a y^b z^c`, and
conjugation by an element `h` acting on `Q/Z` through a matrix `M` is described by
`Acts h M : ∀ v c, ∃ c', h E(v, c) h⁻¹ = E(M v, c')`.
-/

public section

namespace CFSG.LeanEval.Ore.J4D

open Subgroup
open scoped Matrix

variable {G : Type*} [Group G]

theorem pv {g : G} (hg : g ^ 11 = 1) (u w : ZMod 11) : g ^ u.val * g ^ w.val = g ^ (u + w).val := by
  rw [← pow_add, ZMod.val_add]
  conv_lhs => rw [← Nat.div_add_mod (u.val + w.val) 11, pow_add, pow_mul, hg, one_pow, one_mul]

theorem pvn {g : G} (hg : g ^ 11 = 1) (n : ℕ) : g ^ n = g ^ (n : ZMod 11).val := by
  rw [ZMod.val_natCast]
  conv_lhs => rw [← Nat.div_add_mod n 11, pow_add, pow_mul, hg, one_pow, one_mul]

theorem two_pow_surj : ∀ c : ZMod 11, c ≠ 0 → ∃ j : Fin 10, (2 : ZMod 11) ^ (j : ℕ) = c := by decide

theorem val_one' : (1 : ZMod 11).val = 1 := rfl

/-- the hypotheses: `z = [x, y]` is central of order `11`, `x`, `y` of order dividing `11` -/
structure Ext11 (x y z : G) : Prop where
  hz : z = x * y * x⁻¹ * y⁻¹
  zx : z * x = x * z
  zy : z * y = y * z
  x11 : x ^ 11 = 1
  y11 : y ^ 11 = 1
  z11 : z ^ 11 = 1

variable {x y z : G}

/-- normal form -/
@[expose] def Ee (x y z : G) (a b c : ZMod 11) : G := x ^ a.val * y ^ b.val * z ^ c.val

namespace Ext11

variable (H : Ext11 x y z)
include H

theorem cx (n : ℕ) : z * x ^ n = x ^ n * z := (Commute.pow_right (show Commute z x from H.zx) n).eq

theorem cy (n : ℕ) : z * y ^ n = y ^ n * z := (Commute.pow_right (show Commute z y from H.zy) n).eq

theorem cz (n m : ℕ) : z ^ m * x ^ n = x ^ n * z ^ m :=
  ((Commute.pow_right (show Commute z x from H.zx) n).pow_left m).eq

theorem czy (n m : ℕ) : z ^ m * y ^ n = y ^ n * z ^ m :=
  ((Commute.pow_right (show Commute z y from H.zy) n).pow_left m).eq

/-- `y x = x y z⁻¹` -/
theorem yx : y * x = x * y * z⁻¹ := by
  have h1 : x * y = z * y * x := by rw [H.hz]; group
  have h2 : z * (y * x) = x * y := by rw [h1]; group
  calc y * x = z⁻¹ * (z * (y * x)) := by group
    _ = z⁻¹ * (x * y) := by rw [h2]
    _ = x * y * z⁻¹ := by
      have : z⁻¹ * (x * y) = (x * y) * z⁻¹ := by
        have hc : Commute z (x * y) := (show Commute z x from H.zx).mul_right (show Commute z y from H.zy)
        exact (hc.inv_left).eq
      exact this

theorem zinv : z⁻¹ = z ^ 10 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ']; exact H.z11

theorem yx' : y * x = x * y * z ^ 10 := by rw [H.yx, H.zinv]

theorem y_xpow (A : ℕ) : y * x ^ A = x ^ A * y * z ^ (10 * A) := by
  induction A with
  | zero => simp
  | succ A ih =>
    calc y * x ^ (A + 1) = (y * x ^ A) * x := by rw [pow_succ]; group
      _ = x ^ A * y * z ^ (10 * A) * x := by rw [ih]
      _ = x ^ A * y * (z ^ (10 * A) * x) := by group
      _ = x ^ A * y * (x * z ^ (10 * A)) := by
        have := H.cz 1 (10 * A); rw [pow_one] at this; rw [this]
      _ = x ^ A * (y * x) * z ^ (10 * A) := by group
      _ = x ^ A * (x * y * z ^ 10) * z ^ (10 * A) := by rw [H.yx']
      _ = x ^ (A + 1) * y * z ^ (10 * (A + 1)) := by
        rw [pow_succ, show 10 * (A + 1) = 10 + 10 * A by ring, pow_add]; group

theorem ypow_xpow (B A : ℕ) : y ^ B * x ^ A = x ^ A * y ^ B * z ^ (10 * A * B) := by
  induction B with
  | zero => simp
  | succ B ih =>
    calc y ^ (B + 1) * x ^ A = y * (y ^ B * x ^ A) := by rw [pow_succ', mul_assoc]
      _ = y * (x ^ A * y ^ B * z ^ (10 * A * B)) := by rw [ih]
      _ = (y * x ^ A) * y ^ B * z ^ (10 * A * B) := by group
      _ = x ^ A * y * z ^ (10 * A) * y ^ B * z ^ (10 * A * B) := by rw [H.y_xpow]
      _ = x ^ A * y * (z ^ (10 * A) * y ^ B) * z ^ (10 * A * B) := by group
      _ = x ^ A * y * (y ^ B * z ^ (10 * A)) * z ^ (10 * A * B) := by rw [H.czy B (10 * A)]
      _ = x ^ A * (y * y ^ B) * (z ^ (10 * A) * z ^ (10 * A * B)) := by group
      _ = x ^ A * y ^ (B + 1) * z ^ (10 * A * (B + 1)) := by
        rw [← pow_add, pow_succ', show 10 * A + 10 * A * B = 10 * A * (B + 1) by ring]

theorem mulE_nat (A B C A' B' C' : ℕ) :
    x ^ A * y ^ B * z ^ C * (x ^ A' * y ^ B' * z ^ C') =
      x ^ (A + A') * y ^ (B + B') * z ^ (C + C' + 10 * A' * B) := by
  calc x ^ A * y ^ B * z ^ C * (x ^ A' * y ^ B' * z ^ C')
      = x ^ A * y ^ B * (z ^ C * x ^ A') * y ^ B' * z ^ C' := by group
    _ = x ^ A * y ^ B * (x ^ A' * z ^ C) * y ^ B' * z ^ C' := by rw [H.cz A' C]
    _ = x ^ A * (y ^ B * x ^ A') * (z ^ C * y ^ B') * z ^ C' := by group
    _ = x ^ A * (x ^ A' * y ^ B * z ^ (10 * A' * B)) * (y ^ B' * z ^ C) * z ^ C' := by
        rw [H.ypow_xpow B A', H.czy B' C]
    _ = x ^ A * x ^ A' * y ^ B * (z ^ (10 * A' * B) * y ^ B') * z ^ C * z ^ C' := by group
    _ = x ^ A * x ^ A' * y ^ B * (y ^ B' * z ^ (10 * A' * B)) * z ^ C * z ^ C' := by
        rw [H.czy B' (10 * A' * B)]
    _ = x ^ (A + A') * y ^ (B + B') * z ^ (C + C' + 10 * A' * B) := by
        rw [pow_add, pow_add, pow_add, pow_add]
        group

theorem Ee_mul (a b c a' b' c' : ZMod 11) :
    Ee x y z a b c * Ee x y z a' b' c' = Ee x y z (a + a') (b + b') (c + c' + 10 * (a' * b)) := by
  unfold Ee
  rw [H.mulE_nat]
  have hx : x ^ (a.val + a'.val) = x ^ (a + a').val := by rw [pow_add]; exact pv H.x11 a a'
  have hy : y ^ (b.val + b'.val) = y ^ (b + b').val := by rw [pow_add]; exact pv H.y11 b b'
  have hz : z ^ (c.val + c'.val + 10 * a'.val * b.val) = z ^ (c + c' + 10 * (a' * b)).val := by
    rw [pvn H.z11]
    congr 2
    push_cast
    simp [ZMod.natCast_zmod_val]
    ring
  rw [hx, hy, hz]

theorem Ee_congr {a b c a' b' c' : ZMod 11} (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    Ee x y z a b c = Ee x y z a' b' c' := by subst h1 h2 h3; rfl

theorem Ee_zero : Ee x y z 0 0 0 = 1 := by simp [Ee]

theorem Ee_pow (p q r : ZMod 11) (n : ℕ) :
    (Ee x y z p q r) ^ n =
      Ee x y z (n * p) (n * q) (n * r + 10 * (p * q) * (n.choose 2 : ℕ)) := by
  induction n with
  | zero => simp [Ee]
  | succ n ih =>
    rw [pow_succ, ih, H.Ee_mul]
    have hc : (((n + 1).choose 2 : ℕ) : ZMod 11) = (n.choose 2 : ℕ) + n := by
      rw [Nat.choose_succ_succ]; simp [add_comm]
    refine H.Ee_congr ?_ ?_ ?_
    · push_cast; ring
    · push_cast; ring
    · rw [hc]; push_cast; ring

theorem Ee_x (a b c : ZMod 11) : Ee x y z a b c * x = Ee x y z (a + 1) b (c + 10 * b) := by
  have h1 : x = Ee x y z 1 0 0 := by unfold Ee; rw [val_one']; simp
  calc Ee x y z a b c * x = Ee x y z a b c * Ee x y z 1 0 0 := by rw [← h1]
    _ = _ := by
      rw [H.Ee_mul]
      exact H.Ee_congr rfl (by ring) (by ring)

theorem Ee_y (a b c : ZMod 11) : Ee x y z a b c * y = Ee x y z a (b + 1) c := by
  have h1 : y = Ee x y z 0 1 0 := by unfold Ee; rw [val_one']; simp
  calc Ee x y z a b c * y = Ee x y z a b c * Ee x y z 0 1 0 := by rw [← h1]
    _ = _ := by
      rw [H.Ee_mul]
      exact H.Ee_congr (by ring) rfl (by ring)

theorem Ee_xinv (a b c : ZMod 11) : Ee x y z a b c * x⁻¹ = Ee x y z (a + 10) b (c + b) := by
  have h1 : x⁻¹ = Ee x y z 10 0 0 := by
    have : x⁻¹ = x ^ 10 := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ']; exact H.x11
    rw [this]
    have h10 : (10 : ZMod 11).val = 10 := by decide
    simp [Ee, h10]
  rw [h1, H.Ee_mul]
  exact H.Ee_congr rfl (by ring) (by
    have h : (100 : ZMod 11) = 1 := by decide
    calc c + 0 + 10 * (10 * b) = c + 100 * b := by ring
      _ = c + b := by rw [h, one_mul])

theorem Ee_yinv (a b c : ZMod 11) : Ee x y z a b c * y⁻¹ = Ee x y z a (b + 10) c := by
  have h1 : y⁻¹ = Ee x y z 0 10 0 := by
    have : y⁻¹ = y ^ 10 := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ']; exact H.y11
    rw [this]
    have h10 : (10 : ZMod 11).val = 10 := by decide
    simp [Ee, h10]
  rw [h1, H.Ee_mul]
  exact H.Ee_congr (by ring) rfl (by ring)

/-- every element of `⟨x, y⟩` has a normal form -/
theorem normal_form {q : G} (hq : q ∈ closure ({x, y} : Set G)) : ∃ a b c, q = Ee x y z a b c := by
  refine Subgroup.closure_induction_right (p := fun q _ => ∃ a b c, q = Ee x y z a b c)
    ⟨0, 0, 0, H.Ee_zero.symm⟩ ?_ ?_ hq
  · rintro q - g hg ⟨a, b, c, rfl⟩
    rcases hg with rfl | rfl
    · exact ⟨_, _, _, H.Ee_x a b c⟩
    · exact ⟨_, _, _, H.Ee_y a b c⟩
  · rintro q - g hg ⟨a, b, c, rfl⟩
    rcases hg with rfl | rfl
    · exact ⟨_, _, _, H.Ee_xinv a b c⟩
    · exact ⟨_, _, _, H.Ee_yinv a b c⟩

/-- `h` acts on `Q / Z` by the matrix `M` -/
@[expose] def Acts (x y z h : G) (M : Matrix (Fin 2) (Fin 2) (ZMod 11)) : Prop :=
  ∀ (v : Fin 2 → ZMod 11) (c : ZMod 11), ∃ c' : ZMod 11,
    h * Ee x y z (v 0) (v 1) c * h⁻¹ = Ee x y z ((M.mulVec v) 0) ((M.mulVec v) 1) c'

theorem acts_one : Acts x y z 1 1 := by
  intro v c
  exact ⟨c, by simp⟩

theorem acts_mul {h₁ h₂ : G} {M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod 11)}
    (a₁ : Acts x y z h₁ M₁) (a₂ : Acts x y z h₂ M₂) : Acts x y z (h₁ * h₂) (M₁ * M₂) := by
  intro v c
  obtain ⟨c₂, hc₂⟩ := a₂ v c
  obtain ⟨c₁, hc₁⟩ := a₁ (M₂.mulVec v) c₂
  refine ⟨c₁, ?_⟩
  rw [← Matrix.mulVec_mulVec] at *
  calc h₁ * h₂ * Ee x y z (v 0) (v 1) c * (h₁ * h₂)⁻¹
      = h₁ * (h₂ * Ee x y z (v 0) (v 1) c * h₂⁻¹) * h₁⁻¹ := by group
    _ = _ := by rw [hc₂, hc₁]

theorem acts_gen {h : G} {P1 P2 Q1 Q2 R1 R2 : ZMod 11} {k : ℕ}
    (hX : h * x * h⁻¹ = Ee x y z P1 P2 R1) (hY : h * y * h⁻¹ = Ee x y z Q1 Q2 R2)
    (hZ : h * z * h⁻¹ = z ^ k) : Acts x y z h !![P1, Q1; P2, Q2] := by
  intro v c
  have e : h * Ee x y z (v 0) (v 1) c * h⁻¹ =
      (h * x * h⁻¹) ^ (v 0).val * (h * y * h⁻¹) ^ (v 1).val * (h * z * h⁻¹) ^ c.val := by
    unfold Ee
    rw [conj_pow, conj_pow, conj_pow]; group
  rw [e, hX, hY, hZ, H.Ee_pow, H.Ee_pow, ← pow_mul]
  have hzk : z ^ (k * c.val) = Ee x y z 0 0 (k * c) := by
    unfold Ee
    simp only [ZMod.val_zero, pow_zero, one_mul]
    rw [pvn H.z11]
    congr 2
    push_cast
    simp [ZMod.natCast_zmod_val]
  rw [hzk, H.Ee_mul, H.Ee_mul]
  refine ⟨_, H.Ee_congr ?_ ?_ rfl⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ZMod.natCast_zmod_val]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ZMod.natCast_zmod_val]; ring

theorem y_conj_x1 : y * x * y⁻¹ = x * z ^ 10 := by
  have : y * x * y⁻¹ = (x * y * z ^ 10) * y⁻¹ := by rw [H.yx']
  rw [this]
  have hc : z ^ 10 * y = y * z ^ 10 := by
    have := H.czy 1 10; rwa [pow_one] at this
  calc x * y * z ^ 10 * y⁻¹ = x * (y * z ^ 10) * y⁻¹ := by group
    _ = x * (z ^ 10 * y) * y⁻¹ := by rw [hc]
    _ = x * z ^ 10 := by group

theorem y_conj_x (k : ℕ) : y ^ k * x * (y ^ k)⁻¹ = x * z ^ (10 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : z ^ (10 * k) * y = y * z ^ (10 * k) := by
      have := H.czy 1 (10 * k); rwa [pow_one] at this
    calc y ^ (k + 1) * x * (y ^ (k + 1))⁻¹ = y * (y ^ k * x * (y ^ k)⁻¹) * y⁻¹ := by
          rw [pow_succ']; group
      _ = y * (x * z ^ (10 * k)) * y⁻¹ := by rw [ih]
      _ = (y * x * y⁻¹) * (y * z ^ (10 * k) * y⁻¹) := by group
      _ = (x * z ^ 10) * (z ^ (10 * k)) := by
          rw [H.y_conj_x1, ← hc]; group
      _ = x * z ^ (10 * (k + 1)) := by
          rw [mul_assoc, ← pow_add]; congr 2; ring

theorem acts_closure {M1 M2 : Matrix (Fin 2) (Fin 2) (ZMod 11)} {h1 h2 : G}
    (a1 : Acts x y z h1 M1) (a2 : Acts x y z h2 M2) {g : Matrix (Fin 2) (Fin 2) (ZMod 11)}
    (hg : g ∈ Submonoid.closure ({M1, M2} : Set (Matrix (Fin 2) (Fin 2) (ZMod 11)))) :
    ∃ h : G, Acts x y z h g := by
  induction hg using Submonoid.closure_induction with
  | mem m hm =>
    rcases hm with rfl | rfl
    · exact ⟨h1, a1⟩
    · exact ⟨h2, a2⟩
  | one => exact ⟨1, H.acts_one⟩
  | mul g1 g2 _ _ ih1 ih2 =>
    obtain ⟨k1, hk1⟩ := ih1
    obtain ⟨k2, hk2⟩ := ih2
    exact ⟨k1 * k2, H.acts_mul hk1 hk2⟩

theorem conj_iter' {n t : G} {m : ℕ} (hn : n * t * n⁻¹ = t ^ m) (j : ℕ) :
    n ^ j * t * (n ^ j)⁻¹ = t ^ (m ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : n ^ (j + 1) * t * (n ^ (j + 1))⁻¹ = n * (n ^ j * t * (n ^ j)⁻¹) * n⁻¹ := by
      rw [pow_succ']; group
    rw [this, ih]
    have h0 : (n * t * n⁻¹) ^ (m ^ j) = n * t ^ (m ^ j) * n⁻¹ := conj_pow
    rw [← h0, hn, ← pow_mul, pow_succ, mul_comm]

/-- every non-trivial element of `⟨x, y⟩` is conjugate to `z` or to `x` -/
theorem classify {h₁ h₂ : G}
    (h1x : h₁ * x * h₁⁻¹ = x ^ 7 * y ^ 3 * z ^ 2) (h1y : h₁ * y * h₁⁻¹ = x ^ 3 * y ^ 3 * z ^ 9)
    (h1z : h₁ * z * h₁⁻¹ = z)
    (h2x : h₂ * x * h₂⁻¹ = x ^ 8 * y ^ 6 * z ^ 3) (h2y : h₂ * y * h₂⁻¹ = x ^ 10 * y ^ 5 * z ^ 8)
    (h2z : h₂ * z * h₂⁻¹ = z ^ 2)
    (htr : ∀ v w : Fin 2 → ZMod 11, v ≠ 0 → w ≠ 0 →
      ∃ g ∈ Submonoid.closure ({!![7, 3; 3, 3], !![8, 10; 6, 5]} :
        Set (Matrix (Fin 2) (Fin 2) (ZMod 11))), g.mulVec v = w)
    {q : G} (hq : q ∈ closure ({x, y} : Set G)) (hq1 : q ≠ 1) :
    (∃ g, g * z * g⁻¹ = q) ∨ (∃ g, g * x * g⁻¹ = q) := by
  have a1 : Acts x y z h₁ !![7, 3; 3, 3] :=
    H.acts_gen (P1 := 7) (P2 := 3) (Q1 := 3) (Q2 := 3) (R1 := 2) (R2 := 9) (k := 1)
      (by rw [h1x]; rfl) (by rw [h1y]; rfl) (by rw [h1z, pow_one])
  have a2 : Acts x y z h₂ !![8, 10; 6, 5] :=
    H.acts_gen (P1 := 8) (P2 := 6) (Q1 := 10) (Q2 := 5) (R1 := 3) (R2 := 8) (k := 2)
      (by rw [h2x]; rfl) (by rw [h2y]; rfl) h2z
  obtain ⟨a, b, c, rfl⟩ := H.normal_form hq
  by_cases hv : (![a, b] : Fin 2 → ZMod 11) = 0
  · -- central
    left
    have ha : a = 0 := by simpa using congrFun hv 0
    have hb : b = 0 := by simpa using congrFun hv 1
    subst ha hb
    have hc : c ≠ 0 := by
      rintro rfl; exact hq1 H.Ee_zero
    obtain ⟨j, hj⟩ := two_pow_surj c hc
    refine ⟨h₂ ^ (j : ℕ), ?_⟩
    rw [H.conj_iter' h2z, pvn H.z11 (2 ^ (j : ℕ))]
    unfold Ee
    simp only [ZMod.val_zero, pow_zero, one_mul]
    congr 2
    push_cast
    exact hj
  · right
    obtain ⟨g, hg, hgv⟩ := htr ![a, b] ![1, 0] hv (by
      intro h; have := congrFun h 0; simp at this; exact absurd this (by decide))
    obtain ⟨h, hh⟩ := H.acts_closure a1 a2 hg
    obtain ⟨c', hc'⟩ := hh ![a, b] c
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hc'
    rw [hgv] at hc'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hc'
    -- `h q h⁻¹ = Ee 1 0 c' = x z^{c'}`
    have hx : Ee x y z 1 0 c' = x * z ^ c'.val := by
      unfold Ee; rw [val_one']; simp
    rw [hx] at hc'
    obtain ⟨k, hk⟩ : ∃ k : ℕ, z ^ (10 * k) = z ^ c'.val := by
      refine ⟨(10 * c').val, ?_⟩
      rw [pvn H.z11 (10 * (10 * c').val)]
      congr 2
      push_cast
      simp [ZMod.natCast_zmod_val]
      have h : (100 : ZMod 11) = 1 := by decide
      calc (10 : ZMod 11) * (10 * c') = 100 * c' := by ring
        _ = c' := by rw [h, one_mul]
    refine ⟨h⁻¹ * y ^ k, ?_⟩
    have hy := H.y_conj_x k
    rw [hk] at hy
    calc h⁻¹ * y ^ k * x * (h⁻¹ * y ^ k)⁻¹ = h⁻¹ * (y ^ k * x * (y ^ k)⁻¹) * h := by group
      _ = h⁻¹ * (x * z ^ c'.val) * h := by rw [hy]
      _ = h⁻¹ * (h * Ee x y z a b c * h⁻¹) * h := by rw [hc']
      _ = Ee x y z a b c := by group

end Ext11

end CFSG.LeanEval.Ore.J4D
