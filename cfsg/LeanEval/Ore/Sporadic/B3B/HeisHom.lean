module

public import LeanEval.Ore.Sporadic.B3B.Heis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group

/-!
# Heisenberg relations in a group: normal form for products of powers

`r : ℕ → G`, `z` central of order dividing 3, `r i ^ 3 = 1`, `⁅r i, r j⁆ = z^{ω i j}` for `i < j`.
`P n v = ∏_{i<n} r_i^{v_i}` satisfies `P n v * P n w = P n (v+w) * z^{e n v w}` with
`e n v w = Σ_{j<i<n} ω_ij v_i w_j`.
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- data of a Heisenberg presentation in `G` -/
structure HPres (G : Type*) [Group G] where
  r : ℕ → G
  z : G
  ω : ℕ → ℕ → F3
  z3 : z ^ 3 = 1
  zc : ∀ g : G, g * z = z * g
  r3 : ∀ i, r i ^ 3 = 1
  comm : ∀ i j, i < j → ⁅r i, r j⁆ = z ^ (ω i j).val

namespace HPres

variable (H : HPres G)

/-- `z^a` for `a ∈ 𝔽₃` -/
@[expose] def zp (a : F3) : G := H.z ^ a.val

theorem zp_nat (n : ℕ) : H.zp (n : F3) = H.z ^ n := by
  unfold zp
  have h : ((n : F3)).val = n % 3 := ZMod.val_natCast 3 n
  rw [h]
  conv_rhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, H.z3, one_pow, mul_one]

theorem zp_add (a b : F3) : H.zp (a + b) = H.zp a * H.zp b := by
  have ha : (a : F3) = (a.val : F3) := (ZMod.natCast_zmod_val a).symm
  have hb : (b : F3) = (b.val : F3) := (ZMod.natCast_zmod_val b).symm
  rw [ha, hb, ← Nat.cast_add, zp_nat, zp_nat, zp_nat, pow_add]

theorem zp_zero : H.zp 0 = 1 := by
  have := H.zp_nat 0
  simpa using this

/-- `r_i^a` for `a ∈ 𝔽₃` -/
@[expose] def rp (i : ℕ) (a : F3) : G := H.r i ^ a.val

theorem rp_nat (i n : ℕ) : H.rp i (n : F3) = H.r i ^ n := by
  unfold rp
  have h : ((n : F3)).val = n % 3 := ZMod.val_natCast 3 n
  rw [h]
  conv_rhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, H.r3 i, one_pow, mul_one]

theorem rp_add (i : ℕ) (a b : F3) : H.rp i (a + b) = H.rp i a * H.rp i b := by
  have ha : (a : F3) = (a.val : F3) := (ZMod.natCast_zmod_val a).symm
  have hb : (b : F3) = (b.val : F3) := (ZMod.natCast_zmod_val b).symm
  rw [ha, hb, ← Nat.cast_add, rp_nat, rp_nat, rp_nat, pow_add]

theorem zp_central (a : F3) (g : G) : g * H.zp a = H.zp a * g :=
  (Commute.pow_right (H.zc g) a.val)

theorem zp_neg (a : F3) : H.zp (-a) = (H.zp a)⁻¹ := by
  have h : H.zp (-a) * H.zp a = 1 := by rw [← H.zp_add, neg_add_cancel, H.zp_zero]
  exact eq_inv_of_mul_eq_one_left h

/-- `r_i r_j = z^ω r_j r_i` for `i < j` -/
theorem comm11 {i j : ℕ} (h : i < j) : H.r i * H.r j = H.z ^ (H.ω i j).val * (H.r j * H.r i) := by
  have := H.comm i j h
  rw [commutatorElement_def] at this
  calc H.r i * H.r j = (H.r i * H.r j * (H.r i)⁻¹ * (H.r j)⁻¹) * (H.r j * H.r i) := by group
    _ = _ := by rw [this]

theorem zpow_central (m : ℕ) (g : G) : g * H.z ^ m = H.z ^ m * g := Commute.pow_right (H.zc g) m

theorem comm_m1 {i j : ℕ} (h : i < j) (m : ℕ) :
    H.r i ^ m * H.r j = H.z ^ (m * (H.ω i j).val) * (H.r j * H.r i ^ m) := by
  set w := (H.ω i j).val
  induction m with
  | zero => simp
  | succ m ih =>
    have hz : ∀ k : ℕ, ∀ g : G, g * H.z ^ k = H.z ^ k * g := fun k g => H.zpow_central k g
    calc H.r i ^ (m + 1) * H.r j = H.r i ^ m * (H.r i * H.r j) := by rw [pow_succ, mul_assoc]
      _ = H.r i ^ m * (H.z ^ w * (H.r j * H.r i)) := by rw [comm11 H h]
      _ = H.z ^ w * (H.r i ^ m * (H.r j * H.r i)) := by rw [← mul_assoc, hz, mul_assoc]
      _ = H.z ^ w * ((H.r i ^ m * H.r j) * H.r i) := by rw [mul_assoc]
      _ = H.z ^ w * ((H.z ^ (m * w) * (H.r j * H.r i ^ m)) * H.r i) := by rw [ih]
      _ = H.z ^ w * (H.z ^ (m * w) * (H.r j * (H.r i ^ m * H.r i))) := by
          rw [mul_assoc (H.z ^ (m * w)), mul_assoc (H.r j)]
      _ = H.z ^ ((m + 1) * w) * (H.r j * H.r i ^ (m + 1)) := by
          rw [← mul_assoc, ← pow_add, ← pow_succ]
          congr 2
          ring

theorem comm_mk {i j : ℕ} (h : i < j) (m k : ℕ) :
    H.r i ^ m * H.r j ^ k = H.z ^ (m * k * (H.ω i j).val) * (H.r j ^ k * H.r i ^ m) := by
  set w := (H.ω i j).val
  induction k with
  | zero => simp
  | succ k ih =>
    have hz : ∀ k : ℕ, ∀ g : G, g * H.z ^ k = H.z ^ k * g := fun k g => H.zpow_central k g
    calc H.r i ^ m * H.r j ^ (k + 1) = (H.r i ^ m * H.r j ^ k) * H.r j := by
          rw [pow_succ, ← mul_assoc]
      _ = (H.z ^ (m * k * w) * (H.r j ^ k * H.r i ^ m)) * H.r j := by rw [ih]
      _ = H.z ^ (m * k * w) * (H.r j ^ k * (H.r i ^ m * H.r j)) := by simp only [mul_assoc]
      _ = H.z ^ (m * k * w) * (H.r j ^ k * (H.z ^ (m * w) * (H.r j * H.r i ^ m))) := by
          rw [comm_m1 H h m]
      _ = H.z ^ (m * k * w) * (H.z ^ (m * w) * (H.r j ^ k * (H.r j * H.r i ^ m))) := by
          rw [← mul_assoc (H.r j ^ k), hz]; simp only [mul_assoc]
      _ = H.z ^ (m * k * w + m * w) * (H.r j ^ k * (H.r j * H.r i ^ m)) := by
          rw [pow_add]; simp only [mul_assoc]
      _ = H.z ^ (m * (k + 1) * w) * (H.r j ^ (k + 1) * H.r i ^ m) := by
          rw [show m * (k + 1) * w = m * k * w + m * w by ring, pow_succ]; simp only [mul_assoc]

/-- commutation of the `𝔽₃`-powers: `r_i^a r_j^b = z^{ab ω_ij} r_j^b r_i^a` for `i < j` -/
theorem rp_comm {i j : ℕ} (h : i < j) (a b : F3) :
    H.rp i a * H.rp j b = H.zp (a * b * H.ω i j) * (H.rp j b * H.rp i a) := by
  unfold rp
  rw [comm_mk H h a.val b.val]
  congr 1
  have : (a * b * H.ω i j) = ((a.val * b.val * (H.ω i j).val : ℕ) : F3) := by
    simp [ZMod.natCast_zmod_val]
  rw [this, zp_nat]

/-- the ordered product `∏_{i<n} r_i^{v_i}` -/
@[expose] def P (n : ℕ) (v : ℕ → F3) : G := ((List.range n).map (fun i => H.rp i (v i))).prod

theorem P_zero (v : ℕ → F3) : H.P 0 v = 1 := by simp [P]

theorem P_succ (n : ℕ) (v : ℕ → F3) : H.P (n + 1) v = H.P n v * H.rp n (v n) := by
  simp [P, List.range_succ]

theorem rp_zero (i : ℕ) : H.rp i 0 = 1 := by simp [rp]

/-- the exponent when moving `r_n^a` past `P m w` -/
@[expose] def mv (n m : ℕ) (w : ℕ → F3) : F3 := ∑ j ∈ Finset.range m, H.ω j n * w j

theorem swap_inv (c x y : G) (h : y * x = c * (x * y)) : x * y = c⁻¹ * (y * x) := by
  rw [h]; simp

/-- `r_n^a r_m^b = z^{-abω_mn} r_m^b r_n^a` for `m < n` -/
theorem rp_comm_rev {m n : ℕ} (h : m < n) (a b : F3) :
    H.rp n a * H.rp m b = H.zp (-(a * (H.ω m n * b))) * (H.rp m b * H.rp n a) := by
  have hc := H.rp_comm h b a
  have e := swap_inv (H.zp (b * a * H.ω m n)) (H.rp n a) (H.rp m b) hc
  rw [e, ← H.zp_neg]
  congr 2
  ring

theorem move (n : ℕ) (a : F3) (w : ℕ → F3) :
    ∀ m, m ≤ n → H.rp n a * H.P m w = H.zp (-(a * H.mv n m w)) * (H.P m w * H.rp n a) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [P_zero, mv, zp_zero]
  | succ m ih =>
    intro hm
    have hmn : m < n := hm
    have h1 := ih hmn.le
    have h2 := H.rp_comm_rev hmn a (w m)
    have hsum : H.mv n (m + 1) w = H.mv n m w + H.ω m n * w m := by
      simp [mv, Finset.sum_range_succ]
    have hzz : H.zp (-(a * H.mv n (m + 1) w)) =
        H.zp (-(a * H.mv n m w)) * H.zp (-(a * (H.ω m n * w m))) := by
      rw [← H.zp_add, hsum]; congr 1; ring
    calc H.rp n a * H.P (m + 1) w = H.rp n a * (H.P m w * H.rp m (w m)) := by rw [P_succ]
      _ = (H.rp n a * H.P m w) * H.rp m (w m) := by rw [mul_assoc]
      _ = (H.zp (-(a * H.mv n m w)) * (H.P m w * H.rp n a)) * H.rp m (w m) := by rw [h1]
      _ = H.zp (-(a * H.mv n m w)) * (H.P m w * (H.rp n a * H.rp m (w m))) := by
          simp only [mul_assoc]
      _ = H.zp (-(a * H.mv n m w)) * (H.P m w * (H.zp (-(a * (H.ω m n * w m))) *
            (H.rp m (w m) * H.rp n a))) := by rw [h2]
      _ = H.zp (-(a * H.mv n m w)) * (H.zp (-(a * (H.ω m n * w m))) *
            (H.P m w * (H.rp m (w m) * H.rp n a))) := by
          rw [← mul_assoc (H.P m w), H.zp_central, mul_assoc]
      _ = H.zp (-(a * H.mv n (m + 1) w)) * (H.P (m + 1) w * H.rp n a) := by
          rw [hzz, P_succ]; simp only [mul_assoc]

/-- the 2-cocycle of the ordered normal form -/
@[expose] def E (n : ℕ) (v w : ℕ → F3) : F3 := ∑ i ∈ Finset.range n, (-(v i * H.mv i i w))

theorem P_mul (v w : ℕ → F3) : ∀ n, H.P n v * H.P n w = H.P n (v + w) * H.zp (H.E n v w) := by
  intro n
  induction n with
  | zero => simp [P_zero, E, zp_zero]
  | succ n ih =>
    have hm := H.move n (v n) w n le_rfl
    have hE : H.E (n + 1) v w = -(v n * H.mv n n w) + H.E n v w := by
      rw [E, E, Finset.sum_range_succ, add_comm]
    calc H.P (n + 1) v * H.P (n + 1) w
        = H.P n v * (H.rp n (v n) * H.P n w) * H.rp n (w n) := by rw [P_succ, P_succ]; simp only [mul_assoc]
      _ = H.P n v * (H.zp (-(v n * H.mv n n w)) * (H.P n w * H.rp n (v n))) * H.rp n (w n) := by rw [hm]
      _ = H.zp (-(v n * H.mv n n w)) * ((H.P n v * H.P n w) * (H.rp n (v n) * H.rp n (w n))) := by
          rw [← mul_assoc (H.P n v), H.zp_central]; simp only [mul_assoc]
      _ = H.zp (-(v n * H.mv n n w)) * ((H.P n (v + w) * H.zp (H.E n v w)) *
            (H.rp n (v n) * H.rp n (w n))) := by rw [ih]
      _ = H.P (n + 1) (v + w) * H.zp (H.E (n + 1) v w) := by
          rw [hE, H.zp_add, P_succ, Pi.add_apply, H.rp_add]
          have hc : ∀ (a : F3) (g : G), H.zp a * g = g * H.zp a := fun a g => (H.zp_central a g).symm
          calc H.zp (-(v n * H.mv n n w)) * ((H.P n (v + w) * H.zp (H.E n v w)) *
                (H.rp n (v n) * H.rp n (w n)))
              = H.zp (-(v n * H.mv n n w)) * (H.P n (v + w) * (H.zp (H.E n v w) *
                (H.rp n (v n) * H.rp n (w n)))) := by simp only [mul_assoc]
            _ = H.zp (-(v n * H.mv n n w)) * (H.P n (v + w) * ((H.rp n (v n) * H.rp n (w n)) *
                H.zp (H.E n v w))) := by rw [hc (H.E n v w)]
            _ = (H.zp (-(v n * H.mv n n w)) * (H.P n (v + w) * (H.rp n (v n) * H.rp n (w n)))) *
                H.zp (H.E n v w) := by simp only [mul_assoc]
            _ = ((H.P n (v + w) * (H.rp n (v n) * H.rp n (w n))) * H.zp (-(v n * H.mv n n w))) *
                H.zp (H.E n v w) := by rw [hc]
            _ = _ := by simp only [mul_assoc]

end HPres

end CFSG.LeanEval.Ore.B3B
