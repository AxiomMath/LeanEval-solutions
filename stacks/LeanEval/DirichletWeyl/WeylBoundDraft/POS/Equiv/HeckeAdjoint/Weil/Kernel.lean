module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

set_option maxSynthPendingDepth 3

/-!
# EQ-T3: Heisenberg intertwining and the Gauss kernel of `ρ(w)` (abstract part)

For a finite abelian group `G` with a "quadratic form" phase `t : G → ℂ` and its polar phase `s : G
→ G → ℂ`
(`t (x + y) = t x * t y * s x y`), we consider the operators on `G → ℂ`
`S U r = Σ_u s r u U u`, `T U r = t r U r`, the translations `A_x U r = U (r + x)` and the
multipliers `M_y U r = s y r U r`.
With `W x y = M_y A_x` one has the exact commutation rules
`S W(x,y) = s(x,y)⁻¹ W(y,-x) S`, `T W(x,y) = t(x)⁻¹ W(x,y-x) T`, `T⁻¹ W(x,y) = t(x) W(x,y+x) T⁻¹`.
`Intertwines X p q r u` says `X W(x,y) = t(x)^{pr} s(x,y)^{qr} t(y)^{qu} W(px+qy, rx+uy) X` for all
`x y`;
this is stable under composition when the matrices have determinant `1`, and a *unique-up-to-scalar*
kernel is
forced by it when the entry `q` is a unit modulo the exponent of `G` (`kernel_of_intertwines`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv.Weil.Heis

/-- Phase data of a finite quadratic module. -/
structure QuadData (G : Type*) [AddCommGroup G] where
  /-- the quadratic phase -/
  t : G → ℂ
  /-- the polar (bilinear) phase -/
  s : G → G → ℂ
  /-- an exponent of everything -/
  L : ℕ
  t_ne : ∀ x, t x ≠ 0
  s_add_left : ∀ x x' y, s (x + x') y = s x y * s x' y
  s_comm : ∀ x y, s x y = s y x
  t_add : ∀ x y, t (x + y) = t x * t y * s x y
  t_neg : ∀ x, t (-x) = t x
  t_pow : ∀ x, t x ^ L = 1
  L_smul : ∀ x : G, L • x = 0

namespace QuadData

variable {G : Type*} [AddCommGroup G] (D : QuadData G)

lemma s_ne (x y : G) : D.s x y ≠ 0 := by
  intro h
  have := D.t_add x y
  rw [h, mul_zero] at this
  exact D.t_ne _ this

lemma s_add_right (x y y' : G) : D.s x (y + y') = D.s x y * D.s x y' := by
  rw [D.s_comm, D.s_add_left, D.s_comm y, D.s_comm y']

lemma s_zero_left (y : G) : D.s 0 y = 1 := by
  have h := D.s_add_left 0 0 y
  rw [add_zero] at h
  have := D.s_ne 0 y
  exact (mul_left_cancel₀ this (by rw [mul_one]; exact h)).symm

lemma s_zero_right (x : G) : D.s x 0 = 1 := by rw [D.s_comm]; exact D.s_zero_left x

lemma s_neg_left (x y : G) : D.s (-x) y = (D.s x y)⁻¹ := by
  have h := D.s_add_left x (-x) y
  rw [add_neg_cancel, D.s_zero_left] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma s_neg_right (x y : G) : D.s x (-y) = (D.s x y)⁻¹ := by
  rw [D.s_comm, D.s_neg_left, D.s_comm]

lemma s_sub_left (x x' y : G) : D.s (x - x') y = D.s x y * (D.s x' y)⁻¹ := by
  rw [sub_eq_add_neg, D.s_add_left, D.s_neg_left]

lemma s_sub_right (x y y' : G) : D.s x (y - y') = D.s x y * (D.s x y')⁻¹ := by
  rw [sub_eq_add_neg, D.s_add_right, D.s_neg_right]

lemma t_zero : D.t 0 = 1 := by
  have h := D.t_add 0 0
  rw [add_zero, D.s_zero_left, mul_one] at h
  have := D.t_ne 0
  exact (mul_left_cancel₀ this (by rw [mul_one]; exact h)).symm

lemma s_self (x : G) : D.s x x = D.t x ^ 2 := by
  have h := D.t_add x (-x)
  rw [add_neg_cancel, D.t_zero, D.t_neg, D.s_neg_right] at h
  have := D.t_ne x
  have h2 := D.s_ne x x
  rw [eq_comm, mul_inv_eq_one₀ h2] at h
  rw [← h]; ring

lemma t_sub (x y : G) : D.t (x - y) = D.t x * D.t y * (D.s x y)⁻¹ := by
  rw [sub_eq_add_neg, D.t_add, D.t_neg, D.s_neg_right]

lemma s_nsmul_left (n : ℕ) (x y : G) : D.s (n • x) y = D.s x y ^ n := by
  induction n with
  | zero => simp [D.s_zero_left]
  | succ i ih => rw [succ_nsmul, D.s_add_left, ih, pow_succ]

lemma s_zsmul_left (n : ℤ) (x y : G) : D.s (n • x) y = D.s x y ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using D.s_nsmul_left m x y
  · rw [neg_smul, D.s_neg_left]; simpa [zpow_neg] using congrArg (·⁻¹) (D.s_nsmul_left m x y)

lemma s_zsmul_right (n : ℤ) (x y : G) : D.s x (n • y) = D.s x y ^ n := by
  rw [D.s_comm, D.s_zsmul_left, D.s_comm]

lemma t_nsmul (n : ℕ) (x : G) : D.t (n • x) = D.t x ^ (n ^ 2) := by
  induction n with
  | zero => simp [D.t_zero]
  | succ i ih =>
    rw [succ_nsmul, D.t_add, ih, D.s_nsmul_left, D.s_self]
    ring

lemma t_zsmul (n : ℤ) (x : G) : D.t (n • x) = D.t x ^ (n ^ 2) := by
  have hx := D.t_ne x
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa [← zpow_natCast] using D.t_nsmul m x
  · rw [neg_smul, D.t_neg]; simpa [← zpow_natCast] using D.t_nsmul m x

lemma t_comb (α β : ℤ) (x y : G) :
    D.t (α • x + β • y) = D.t x ^ (α ^ 2) * D.t y ^ (β ^ 2) * D.s x y ^ (α * β) := by
  rw [D.t_add, D.t_zsmul, D.t_zsmul, D.s_zsmul_left, D.s_zsmul_right, ← zpow_mul, mul_comm β α]

lemma s_comb (α β γ δ : ℤ) (x y : G) :
    D.s (α • x + β • y) (γ • x + δ • y) =
      D.t x ^ (2 * (α * γ)) * D.s x y ^ (α * δ + β * γ) * D.t y ^ (2 * (β * δ)) := by
  have hx := D.t_ne x
  have hy := D.t_ne y
  have hs := D.s_ne x y
  rw [D.s_add_left, D.s_add_right, D.s_add_right, D.s_zsmul_left, D.s_zsmul_left, D.s_zsmul_right,
    D.s_zsmul_right, D.s_zsmul_left, D.s_zsmul_left, D.s_zsmul_right, D.s_zsmul_right, D.s_self,
    D.s_self, D.s_comm y x]
  simp only [← zpow_mul, ← zpow_natCast]
  push_cast
  rw [zpow_add₀ hs, mul_comm δ α, mul_comm γ β, show 2 * γ * α = 2 * (α * γ) by ring,
    show 2 * δ * β = 2 * (β * δ) by ring]
  ring

section Ops

variable [Fintype G]

/-- Translation `A_x U r = U (r + x)`. -/
def Aop (x : G) : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun U r := U (r + x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Heisenberg operator `W(x,y) U r = s(y,r) U (r + x)`. -/
def Wop (x y : G) : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun U r := D.s y r * U (r + x)
  map_add' U V := by funext r; simp [mul_add]
  map_smul' c U := by funext r; simp; ring

/-- The Fourier operator `S U r = Σ_u s(r,u) U u`. -/
def Sop : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun U r := ∑ u, D.s r u * U u
  map_add' U V := by funext r; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c U := by
    funext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring

/-- `T U r = t r U r`. -/
def Top : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun U r := D.t r * U r
  map_add' U V := by funext r; simp [mul_add]
  map_smul' c U := by funext r; simp; ring

/-- `T⁻¹ U r = (t r)⁻¹ U r`. -/
def Tiop : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun U r := (D.t r)⁻¹ * U r
  map_add' U V := by funext r; simp [mul_add]
  map_smul' c U := by funext r; simp; ring

@[simp] lemma Wop_apply (x y : G) (U : G → ℂ) (r : G) : D.Wop x y U r = D.s y r * U (r + x) := rfl
@[simp] lemma Sop_apply (U : G → ℂ) (r : G) : D.Sop U r = ∑ u, D.s r u * U u := rfl
@[simp] lemma Top_apply (U : G → ℂ) (r : G) : D.Top U r = D.t r * U r := rfl
@[simp] lemma Tiop_apply (U : G → ℂ) (r : G) : D.Tiop U r = (D.t r)⁻¹ * U r := rfl

/-- The scalar in the commutation rule. -/
def lam (x y : G) (p q r u : ℤ) : ℂ := D.t x ^ (p * r) * D.s x y ^ (q * r) * D.t y ^ (q * u)

/-- `X W(x,y) = lam · W(px+qy, rx+uy) X`. -/
def Intertwines (X : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (p q r u : ℤ) : Prop :=
  ∀ (x y : G) (U : G → ℂ), X (D.Wop x y U) = D.lam x y p q r u • D.Wop (p • x + q • y) (r • x + u •
      y) (X U)

lemma intertwines_S : D.Intertwines D.Sop 0 1 (-1) 0 := by
  intro x y U
  funext r
  have hs := D.s_ne x y
  simp only [Sop_apply, Wop_apply, lam, Pi.smul_apply, smul_eq_mul, zero_smul, one_smul, neg_smul,
      zero_add,
    add_zero, mul_zero, zero_mul, zpow_zero, one_mul, mul_one, one_mul, zpow_neg, zpow_one,
        D.s_neg_left]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight x) _ _ fun u => ?_
  simp only [Equiv.coe_addRight, D.s_add_left, D.s_add_right]
  rw [D.s_comm r x, D.s_comm y x]
  have h1 := D.s_ne x r
  field_simp

lemma intertwines_T : D.Intertwines D.Top 1 0 (-1) 1 := by
  intro x y U
  funext r
  simp only [Top_apply, Wop_apply, lam, Pi.smul_apply, smul_eq_mul, one_smul, zero_smul, add_zero,
    neg_smul, zero_mul, zpow_zero, mul_one, one_mul, zpow_neg, zpow_one,
    D.t_add, D.s_add_left, D.s_neg_left]
  have h1 := D.s_ne x r
  have h2 := D.t_ne x
  field_simp
  rw [D.s_comm x r]

lemma intertwines_Ti : D.Intertwines D.Tiop 1 0 1 1 := by
  intro x y U
  funext r
  simp only [Tiop_apply, Wop_apply, lam, Pi.smul_apply, smul_eq_mul, one_smul, zero_smul, add_zero,
    zpow_zero, mul_one, zpow_one,
    D.t_add, D.s_add_left]
  have h1 := D.s_ne r x
  have h2 := D.t_ne x
  have h3 := D.t_ne r
  have h4 := D.s_ne y r
  rw [D.s_comm x r]
  field_simp

/-- Normal form `t x ^ a * s x y ^ b * t y ^ c`. -/
def nf (x y : G) (a b c : ℤ) : ℂ := D.t x ^ a * D.s x y ^ b * D.t y ^ c

lemma nf_mul (x y : G) (a b c a' b' c' : ℤ) :
    D.nf x y a b c * D.nf x y a' b' c' = D.nf x y (a + a') (b + b') (c + c') := by
  have hx := D.t_ne x
  have hy := D.t_ne y
  have hs := D.s_ne x y
  simp only [nf, zpow_add₀ hx, zpow_add₀ hy, zpow_add₀ hs]
  ring

lemma nf_zpow (x y : G) (a b c n : ℤ) :
    D.nf x y a b c ^ n = D.nf x y (a * n) (b * n) (c * n) := by
  simp only [nf, mul_zpow, ← zpow_mul]

lemma nf_congr (x y : G) {a b c a' b' c' : ℤ} (ha : a = a') (hb : b = b') (hc : c = c') :
    D.nf x y a b c = D.nf x y a' b' c' := by rw [ha, hb, hc]

lemma lam_eq_nf (x y : G) (p q r u : ℤ) : D.lam x y p q r u = D.nf x y (p * r) (q * r) (q * u) :=
    rfl

lemma t_comb_nf (α β : ℤ) (x y : G) : D.t (α • x + β • y) = D.nf x y (α ^ 2) (α * β) (β ^ 2) := by
  rw [D.t_comb]; simp only [nf]; ring

lemma s_comb_nf (α β γ δ : ℤ) (x y : G) :
    D.s (α • x + β • y) (γ • x + δ • y) = D.nf x y (2 * (α * γ)) (α * δ + β * γ) (2 * (β * δ)) := by
  rw [D.s_comb]; rfl

lemma lam_arg (x y : G) (p q r u P Q R U : ℤ) :
    D.lam (P • x + Q • y) (R • x + U • y) p q r u =
      D.nf x y (P ^ 2 * (p * r) + 2 * (P * R) * (q * r) + R ^ 2 * (q * u))
        (P * Q * (p * r) + (P * U + Q * R) * (q * r) + R * U * (q * u))
        (Q ^ 2 * (p * r) + 2 * (Q * U) * (q * r) + U ^ 2 * (q * u)) := by
  unfold lam
  rw [t_comb_nf, s_comb_nf, t_comb_nf, nf_zpow, nf_zpow, nf_zpow, nf_mul, nf_mul]

lemma lam_comp (x y : G) (p q r u P Q R U : ℤ) (h : p * u - q * r = 1) :
    D.lam (P • x + Q • y) (R • x + U • y) p q r u * D.lam x y P Q R U =
      D.lam x y (p * P + q * R) (p * Q + q * U) (r * P + u * R) (r * Q + u * U) := by
  rw [D.lam_arg, D.lam_eq_nf, D.lam_eq_nf, D.nf_mul]
  exact D.nf_congr _ _ (by linear_combination (-P * R) * h) (by linear_combination (-Q * R) * h)
    (by linear_combination (-Q * U) * h)

lemma intertwines_congr {X : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {p q r u p' q' r' u' : ℤ}
    (h : D.Intertwines X p q r u) (hp : p = p') (hq : q = q') (hr : r = r') (hu : u = u') :
    D.Intertwines X p' q' r' u' := by
  subst hp hq hr hu; exact h

lemma intertwines_id : D.Intertwines LinearMap.id 1 0 0 1 := by
  intro x y U
  simp [lam]

lemma intertwines_comp {X Y : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {p q r u P Q R U : ℤ}
    (hX : D.Intertwines X p q r u) (hY : D.Intertwines Y P Q R U) (h : p * u - q * r = 1) :
    D.Intertwines (X ∘ₗ Y) (p * P + q * R) (p * Q + q * U) (r * P + u * R) (r * Q + u * U) := by
  intro x y V
  have e1 : p • (P • x + Q • y) + q • (R • x + U • y) = (p * P + q * R) • x + (p * Q + q * U) •
      y := by
    simp only [smul_add, smul_smul, add_smul]; abel
  have e2 : r • (P • x + Q • y) + u • (R • x + U • y) = (r * P + u * R) • x + (r * Q + u * U) •
      y := by
    simp only [smul_add, smul_smul, add_smul]; abel
  simp only [LinearMap.comp_apply]
  rw [hY x y V, map_smul, hX, ← smul_assoc, smul_eq_mul, e1, e2, mul_comm (D.lam x y P Q R U),
      D.lam_comp x y p q r u P Q R U h]

end Ops

/-! ### Pinning the kernel -/

section Pin

variable [Fintype G]

lemma s_pow_L (x y : G) : D.s x y ^ D.L = 1 := by
  have h := D.t_add x y
  have hx := D.t_ne x
  have hy := D.t_ne y
  have hs := D.s_ne x y
  have : D.s x y = D.t (x + y) * (D.t x)⁻¹ * (D.t y)⁻¹ := by
    rw [h]; field_simp
  rw [this, mul_pow, mul_pow, inv_pow, inv_pow, D.t_pow, D.t_pow, D.t_pow]; simp

lemma t_zpow_of_dvd (x : G) {m n : ℤ} (h : (D.L : ℤ) ∣ m - n) : D.t x ^ m = D.t x ^ n := by
  obtain ⟨k, hk⟩ := h
  have hx := D.t_ne x
  have : m = n + D.L * k := by linear_combination hk
  rw [this, zpow_add₀ hx, zpow_mul, zpow_natCast, D.t_pow, one_zpow, mul_one]

lemma s_zpow_of_dvd (x y : G) {m n : ℤ} (h : (D.L : ℤ) ∣ m - n) : D.s x y ^ m = D.s x y ^ n := by
  obtain ⟨k, hk⟩ := h
  have hx := D.s_ne x y
  have : m = n + D.L * k := by linear_combination hk
  rw [this, zpow_add₀ hx, zpow_mul, zpow_natCast, D.s_pow_L, one_zpow, mul_one]

/-- The kernel `K(r,s) = t(r)^(aC) s(r,s)^e t(s)^(dC)`. -/
def kern (a d C e : ℤ) (r s : G) : ℂ := D.t r ^ (a * C) * D.s r s ^ e * D.t s ^ (d * C)

lemma kern_zero (a d C e : ℤ) : D.kern a d C e 0 0 = 1 := by
  simp [kern, D.t_zero, D.s_zero_left]

lemma kern_ne (a d C e : ℤ) (r s : G) : D.kern a d C e r s ≠ 0 := by
  unfold kern
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (D.t_ne _)) (zpow_ne_zero _ (D.s_ne _ _)))
    (zpow_ne_zero _ (D.t_ne _))

lemma kern_shift (a d C e q : ℤ) (r s y : G) :
    D.kern a d C e (r + q • y) s =
      D.kern a d C e r s * (D.t y ^ (q ^ 2 * (a * C)) * D.s y r ^ (q * (a * C)) * D.s y s ^ (q *
          e)) := by
  unfold kern
  rw [D.t_add, D.t_zsmul, D.s_zsmul_right, D.s_add_left, D.s_zsmul_left, D.s_comm r y]
  simp only [mul_zpow, ← zpow_mul]
  ring

lemma kern_sub (a d C e : ℤ) (r s x : G) :
    D.kern a d C e r (s - x) =
      D.kern a d C e r s * (D.s x r ^ (-e) * D.t x ^ (d * C) * D.s x s ^ (-(d * C))) := by
  unfold kern
  rw [D.t_sub, D.s_sub_right, D.s_comm r x, D.s_comm s x]
  simp only [mul_zpow, inv_zpow']
  ring

/-- The two commutation relations pinning down a kernel. -/
def Rel (M : G → G → ℂ) (p q r' u : ℤ) : Prop :=
  (∀ y r s, D.s y s * M r s = D.t y ^ (q * u) * D.s (u • y) r * M (r + q • y) s) ∧
  (∀ x r s, M r (s - x) = D.t x ^ (p * r') * D.s (r' • x) r * M (r + p • x) s)

lemma rel_kern (a d C e p q r' u : ℤ)
    (h1 : (D.L : ℤ) ∣ q * u + q ^ 2 * (a * C)) (h2 : (D.L : ℤ) ∣ u + q * (a * C)) (h3 : (D.L : ℤ) ∣
        q * e - 1)
    (h4 : (D.L : ℤ) ∣ r' + p * (a * C) + e) (h5 : (D.L : ℤ) ∣ p * r' + p ^ 2 * (a * C) - d * C)
    (h6 : (D.L : ℤ) ∣ p * e + d * C) :
    D.Rel (D.kern a d C e) p q r' u := by
  constructor
  · intro y r s
    rw [D.kern_shift, D.s_zsmul_left]
    have e1 : D.t y ^ (q * u) * D.s y r ^ u * (D.kern a d C e r s * (D.t y ^ (q ^ 2 * (a * C)) *
        D.s y r ^ (q * (a * C)) * D.s y s ^ (q * e))) = D.kern a d C e r s *
        (D.t y ^ (q * u + q ^ 2 * (a * C)) * D.s y r ^ (u + q * (a * C)) * D.s y s ^ (q * e)) := by
      simp only [zpow_add₀ (D.t_ne y), zpow_add₀ (D.s_ne y r)]; ring
    rw [e1, D.t_zpow_of_dvd y (n := 0) (by simpa using h1), D.s_zpow_of_dvd y r (n :=
                                             0) (by simpa using h2),
      D.s_zpow_of_dvd y s (n := 1) (by simpa using h3)]
    simp only [zpow_zero, mul_one, zpow_one]; ring
  · intro x r s
    rw [D.kern_sub, D.kern_shift, D.s_zsmul_left]
    have e1 : D.t x ^ (p * r') * D.s x r ^ r' * (D.kern a d C e r s * (D.t x ^ (p ^ 2 * (a * C)) *
        D.s x r ^ (p * (a * C)) * D.s x s ^ (p * e))) = D.kern a d C e r s *
        (D.t x ^ (p * r' + p ^ 2 * (a * C)) * D.s x r ^ (r' + p * (a * C)) * D.s x s ^ (p *
            e)) := by
      simp only [zpow_add₀ (D.t_ne x), zpow_add₀ (D.s_ne x r)]; ring
    rw [e1, D.t_zpow_of_dvd x (m := p * r' + p ^ 2 * (a * C)) (n := d * C) h5,
      D.s_zpow_of_dvd x r (m := r' + p * (a * C)) (n := -e) (by rwa [sub_neg_eq_add]),
      D.s_zpow_of_dvd x s (m := p * e) (n := -(d * C)) (by rwa [sub_neg_eq_add])]
    ring

/-- Uniqueness: two nowhere-vanishing-reference solutions of `Rel` with `q` a unit are proportional.
-/
lemma rel_unique {M M' : G → G → ℂ} {p q r' u : ℤ} (hM : D.Rel M p q r' u) (hM' : D.Rel M' p q r' u)
    (Q' : ℤ) (hQ : ∀ z : G, q • (Q' • z) = z) (hne : ∀ r s, M' r s ≠ 0) (r s : G) :
    M r s * M' 0 0 = M' r s * M 0 0 := by
  have hA : ∀ z s, M z s * M' 0 s = M' z s * M 0 s := by
    intro z s
    have h1 := hM.1 (Q' • z) 0 s
    have h2 := hM'.1 (Q' • z) 0 s
    simp only [D.s_zero_right, zero_add, hQ, mul_one] at h1 h2
    have hne' : D.t (Q' • z) ^ (q * u) ≠ 0 := zpow_ne_zero _ (D.t_ne _)
    apply mul_left_cancel₀ hne'
    calc D.t (Q' • z) ^ (q * u) * (M z s * M' 0 s) = (D.t (Q' • z) ^ (q * u) * M z s) * M' 0 s :=
        by ring
      _ = (D.s (Q' • z) s * M 0 s) * M' 0 s := by rw [h1]
      _ = M 0 s * (D.s (Q' • z) s * M' 0 s) := by ring
      _ = M 0 s * (D.t (Q' • z) ^ (q * u) * M' z s) := by rw [h2]
      _ = _ := by ring
  have hB : ∀ s, M 0 0 = D.t s ^ (p * r') * M (p • s) s := by
    intro s
    have := hM.2 s 0 s
    simpa [D.s_zero_right] using this
  have hB' : ∀ s, M' 0 0 = D.t s ^ (p * r') * M' (p • s) s := by
    intro s
    have := hM'.2 s 0 s
    simpa [D.s_zero_right] using this
  have hC : M 0 0 * M' 0 s = M' 0 0 * M 0 s := by
    rw [hB s, hB' s]
    calc D.t s ^ (p * r') * M (p • s) s * M' 0 s = D.t s ^ (p * r') * (M (p • s) s * M' 0 s) :=
        by ring
      _ = D.t s ^ (p * r') * (M' (p • s) s * M 0 s) := by rw [hA]
      _ = _ := by ring
  apply mul_left_cancel₀ (hne 0 s)
  calc M' 0 s * (M r s * M' 0 0) = (M r s * M' 0 s) * M' 0 0 := by ring
    _ = (M' r s * M 0 s) * M' 0 0 := by rw [hA]
    _ = M' r s * (M' 0 0 * M 0 s) := by ring
    _ = M' r s * (M 0 0 * M' 0 s) := by rw [hC]
    _ = _ := by ring

section Matrix

variable [DecidableEq G]

lemma apply_eq_sum (X : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (U : G → ℂ) (r : G) :
    X U r = ∑ s, X (Pi.single s 1) r * U s := by
  have hU : U = ∑ s, U s • (Pi.single s (1 : ℂ) : G → ℂ) := by
    funext r'
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hU]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

lemma rel_of_intertwines {X : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {p q r' u : ℤ} (h : D.Intertwines X p q r' u) :
    D.Rel (fun r s => X (Pi.single s 1) r) p q r' u := by
  constructor
  · intro y r s
    have h1 := congrFun (h 0 y (Pi.single s 1)) r
    have e : D.Wop 0 y (Pi.single s 1) = D.s y s • (Pi.single s (1 : ℂ) : G → ℂ) := by
      funext r'
      by_cases hr : r' = s
      · subst hr; simp
      · simp [hr]
    rw [e, map_smul] at h1
    simp only [Pi.smul_apply, smul_eq_mul, Wop_apply, lam, smul_zero, zero_add, D.t_zero,
        D.s_zero_left,
      one_zpow, one_mul] at h1
    simpa [mul_assoc] using h1
  · intro x r s
    have h1 := congrFun (h x 0 (Pi.single s 1)) r
    have e : D.Wop x 0 (Pi.single s 1) = (Pi.single (s - x) 1 : G → ℂ) := by
      funext r'
      simp only [Wop_apply, D.s_zero_left, one_mul, Pi.single_apply]
      simp only [eq_sub_iff_add_eq]
    rw [e] at h1
    simp only [Pi.smul_apply, smul_eq_mul, Wop_apply, lam, smul_zero, add_zero, D.t_zero,
        D.s_zero_right,
      one_zpow, mul_one] at h1
    simpa [mul_assoc] using h1

/-- **Pinning.**  If `X` intertwines `W` with matrix `(p q; r' u)`, `q` a unit, and the kernel
exponents are
compatible, then `X` is a scalar multiple of the Gauss kernel. -/
theorem kernel_of_intertwines {X : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {p q r' u : ℤ} (h : D.Intertwines X p q r'
    u)
    (a d C e : ℤ) (Q' : ℤ) (hQ : ∀ z : G, q • (Q' • z) = z)
    (h1 : (D.L : ℤ) ∣ q * u + q ^ 2 * (a * C)) (h2 : (D.L : ℤ) ∣ u + q * (a * C)) (h3 : (D.L : ℤ) ∣
        q * e - 1)
    (h4 : (D.L : ℤ) ∣ r' + p * (a * C) + e) (h5 : (D.L : ℤ) ∣ p * r' + p ^ 2 * (a * C) - d * C)
    (h6 : (D.L : ℤ) ∣ p * e + d * C) :
    ∃ κ : ℂ, ∀ (U : G → ℂ) (r : G), X U r = κ * ∑ s, D.kern a d C e r s * U s ∧
      κ = X (Pi.single 0 1) 0 := by
  refine ⟨X (Pi.single 0 1) 0, fun U r => ⟨?_, rfl⟩⟩
  rw [apply_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := D.rel_unique (D.rel_of_intertwines h) (D.rel_kern a d C e p q r' u h1 h2 h3 h4 h5 h6) Q'
      hQ
    (D.kern_ne a d C e) r s
  rw [D.kern_zero, mul_one] at this
  rw [this]; ring

lemma smul_eq_zero_of_dvd (z : G) {m : ℤ} (h : (D.L : ℤ) ∣ m) : m • z = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [mul_comm, mul_smul, natCast_zsmul, D.L_smul, smul_zero]

/-- **Pinning for words.**  `X` intertwines with `ε·[[d,-c],[-b,a]]` for `[[a,b],[c,d]] ∈ SL₂(ℤ)`,
`ε = ±1`, and
`c` is invertible modulo the exponent: then `X` is a multiple of the Gauss kernel
`t(r)^{aC} s(r,s)^{-εC} t(s)^{dC}`. -/
theorem kernel_of_word {X : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {a b c d ε C : ℤ} (hdet : a * d - b * c = 1)
    (hε : ε * ε = 1) (hcC : (D.L : ℤ) ∣ c * C - 1)
    (h : D.Intertwines X (ε * d) (-(ε * c)) (-(ε * b)) (ε * a)) :
    ∃ κ : ℂ, κ = X (Pi.single 0 1) 0 ∧ ∀ (U : G → ℂ) (r : G),
      X U r = κ * ∑ s, D.kern a d C (-(ε * C)) r s * U s := by
  have hQ : ∀ z : G, (-(ε * c)) • ((-(ε * C)) • z) = z := by
    intro z
    rw [smul_smul]
    have : -(ε * c) * -(ε * C) = 1 + (c * C - 1) + (ε * ε - 1) * (c * C) := by ring
    rw [this, hε, sub_self, zero_mul, add_zero, add_smul, one_smul, D.smul_eq_zero_of_dvd z hcC,
        add_zero]
  have h1 : (D.L : ℤ) ∣ (-(ε * c)) * (ε * a) + (-(ε * c)) ^ 2 * (a * C) := by
    have : -(ε * c) * (ε * a) + (-(ε * c)) ^ 2 * (a * C) = (c * a) * (c * C - 1) + (ε * ε - 1) *
        (c ^ 2 * a * C - c * a) := by ring
    rw [this, hε, sub_self, zero_mul, add_zero]; exact Dvd.dvd.mul_left hcC _
  have h2 : (D.L : ℤ) ∣ ε * a + (-(ε * c)) * (a * C) := by
    have : ε * a + (-(ε * c)) * (a * C) = (-(ε * a)) * (c * C - 1) := by ring
    rw [this]; exact Dvd.dvd.mul_left hcC _
  have h3 : (D.L : ℤ) ∣ (-(ε * c)) * (-(ε * C)) - 1 := by
    have : -(ε * c) * (-(ε * C)) - 1 = (c * C - 1) + (ε * ε - 1) * (c * C) := by ring
    rw [this, hε, sub_self, zero_mul, add_zero]; exact hcC
  have h4 : (D.L : ℤ) ∣ -(ε * b) + (ε * d) * (a * C) + -(ε * C) := by
    have : -(ε * b) + ε * d * (a * C) + -(ε * C) = (ε * b) * (c * C - 1) + (ε * C) * (a * d - b *
        c - 1) := by ring
    rw [this, hdet, sub_self, mul_zero, add_zero]; exact Dvd.dvd.mul_left hcC _
  have h5 : (D.L : ℤ) ∣ (ε * d) * (-(ε * b)) + (ε * d) ^ 2 * (a * C) - d * C := by
    have : ε * d * (-(ε * b)) + (ε * d) ^ 2 * (a * C) - d * C = (d * b) * (c * C - 1) + (d * C) *
        (a * d - b * c - 1)
        + (ε * ε - 1) * (d ^ 2 * a * C - d * b) := by ring
    rw [this, hdet, hε, sub_self, mul_zero, add_zero, zero_mul, add_zero]
    exact Dvd.dvd.mul_left hcC _
  have h6 : (D.L : ℤ) ∣ (ε * d) * (-(ε * C)) + d * C := by
    have : ε * d * (-(ε * C)) + d * C = -(ε * ε - 1) * (d * C) := by ring
    rw [this, hε, sub_self, neg_zero, zero_mul]; exact dvd_zero _
  obtain ⟨κ, hκ⟩ := D.kernel_of_intertwines h a d C (-(ε * C)) (-(ε * C)) hQ h1 h2 h3 h4 h5 h6
  exact ⟨κ, (hκ 0 0).2, fun U r => (hκ U r).1⟩

end Matrix

end Pin

end QuadData

end DirichletWeylBound.POS.Equiv.Weil.Heis
