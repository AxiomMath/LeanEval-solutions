module

public import LeanEval.Ore.Lie.PSU.Small2.Defs
public import LeanEval.Ore.Lie.PSU.Small.Odd3
public import LeanEval.Ore.Lie.PSU.Small.Regular

/-!
# Regularity of the Levi radicals from `UReg` (shared by P2 even and odd)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2

open Matrix Polynomial

variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]

/-- `Y c = d⁻¹ Y` and coprime characteristic polynomials force `Y = 0` -/
theorem sylvester_zero (c e Y : Matrix n n K) (hcop : IsCoprime c.charpoly e.charpoly)
    (h : Y * c = e * Y) : Y = 0 := by
  have hpow : ∀ k : ℕ, Y * c ^ k = e ^ k * Y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← pow_succ]
  have hpoly : ∀ p : K[X], Y * aeval c p = aeval e p * Y := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [mul_add, add_mul, hp, hq]
    | monomial k c' =>
      simp only [aeval_monomial, Algebra.smul_def]
      rw [← Matrix.mul_assoc, ← Algebra.commutes, Matrix.mul_assoc, hpow, ← Matrix.mul_assoc]
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : aeval e u * aeval e c.charpoly = 1 := by
    have := congrArg (aeval e) huv
    simpa [Matrix.aeval_self_charpoly] using this
  have h2 : aeval e c.charpoly * Y = 0 := by
    rw [← hpoly, Matrix.aeval_self_charpoly, Matrix.mul_zero]
  calc Y = (aeval e u * aeval e c.charpoly) * Y := by rw [h1, Matrix.one_mul]
    _ = aeval e u * (aeval e c.charpoly * Y) := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [h2, Matrix.mul_zero]

theorem charpoly_inv_eq_frev (A : Matrix n n K) (h : IsUnit A) : A⁻¹.charpoly = frev A.charpoly := by
  rw [Matrix.charpoly_inv A h, frev, ← Matrix.reverse_charpoly]
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 h
  have hc : A.charpoly.coeff 0 = (-1) ^ Fintype.card n * A.det := by
    have := Matrix.det_eq_sign_charpoly_coeff A
    rcases neg_one_pow_eq_or K (Fintype.card n) with h1 | h1 <;> rw [h1] at this ⊢ <;>
      simp [this]
  have hsq : ((-1 : K) ^ Fintype.card n)⁻¹ = (-1) ^ Fintype.card n := by
    rcases neg_one_pow_eq_or K (Fintype.card n) with h1 | h1 <;> simp [h1]
  have e1 : ((-1 : K[X])) ^ Fintype.card n = C ((-1 : K) ^ Fintype.card n) := by
    simp [C_pow]
  have e2 : ((hd.unit⁻¹ : Kˣ) : K) = (A.det)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec]
  rw [hc, Ring.inverse_of_isUnit hd, e1, e2, mul_inv, hsq, C_mul]

theorem reverse_reverse_of (f : K[X]) (h0 : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  have hd : f.reverse.natDegree = f.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.2 (Or.inr h0), Nat.sub_zero]
  show reflect f.reverse.natDegree f.reverse = f
  rw [hd]
  exact reflect_reflect

theorem frev_frev (f : K[X]) (hm : f.Monic) (h0 : f.coeff 0 ≠ 0) : frev (frev f) = f := by
  have hc : (frev f).coeff 0 = (f.coeff 0)⁻¹ := by
    rw [frev, coeff_C_mul, coeff_zero_reverse, hm.leadingCoeff, mul_one]
  have hrev : (frev f).reverse = C (f.coeff 0)⁻¹ * f.reverse.reverse := by
    rw [frev, reverse_mul_of_domain, reverse_C]
  show C ((frev f).coeff 0)⁻¹ * (frev f).reverse = f
  rw [hc, hrev, reverse_reverse_of f h0, inv_inv, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h0, C_1, one_mul]

theorem eval_one_frev (g : K[X]) (hg0 : g.coeff 0 ≠ 0) : (frev g).eval 1 = 0 ↔ g.eval 1 = 0 := by
  have hrev : g.reverse.eval 1 = 0 ↔ g.eval 1 = 0 := by
    letI : Invertible (1 : K) := invertibleOne
    have := Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id K) (1 : K) g
    rw [invOf_one] at this
    exact this
  rw [frev, eval_mul, eval_C]
  constructor
  · intro h
    exact hrev.1 ((mul_eq_zero.1 h).resolve_left (inv_ne_zero hg0))
  · intro h
    rw [hrev.2 h, mul_zero]

theorem eval_one_ne_zero_of_ureg (σ : K →+* K) (f : K[X]) (hur : UReg σ f) (hf0 : f.coeff 0 ≠ 0) :
    f.eval 1 ≠ 0 := by
  intro h
  have hs0 : (f.map σ).coeff 0 ≠ 0 := by rw [coeff_map]; exact (map_ne_zero σ).2 hf0
  have h2 : (frev (f.map σ)).eval 1 = 0 := by
    rw [eval_one_frev _ hs0]
    have : (f.map σ).eval 1 = σ (f.eval 1) := by
      rw [← eval_map_apply] <;> simp
    rw [this, h, map_zero]
  obtain ⟨u, v, huv⟩ := (show IsCoprime f (frev (f.map σ)) from hur)
  have := congrArg (eval 1) huv
  simp [h, h2] at this

theorem det_sub_one_of_eval (M : Matrix n n K) (h : M.charpoly.eval 1 ≠ 0) : (M - 1).det ≠ 0 := by
  intro h0
  apply h
  rw [Matrix.eval_charpoly]
  have : (Matrix.scalar n (1 : K) - M) = -(M - 1) := by simp
  rw [this, Matrix.det_neg, h0, mul_zero]

theorem charpoly_coeff_zero_ne (M : Matrix n n K) (h : IsUnit M) : M.charpoly.coeff 0 ≠ 0 := by
  have hd : M.det ≠ 0 := (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det M).1 h))
  intro h0
  apply hd
  rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]

open CFSG.LeanEval.Ore.SUn.Cell

variable {m : ℕ}

theorem charpoly_twist (σ : K →+* K) (c : Matrix (Fin m) (Fin m) K) :
    (Jm K m * adjM σ c * Jm K m).charpoly = c.charpoly.map σ := by
  have j := Jm_mul_Jm (K := K) m
  let Ju : (Matrix (Fin m) (Fin m) K)ˣ := ⟨Jm K m, Jm K m, j, j⟩
  have h := Matrix.charpoly_units_conj Ju (adjM σ c)
  have e : ((Ju : Matrix (Fin m) (Fin m) K) * adjM σ c * (Ju : Matrix (Fin m) (Fin m) K)⁻¹) =
      Jm K m * adjM σ c * Jm K m := by
    rw [Matrix.inv_eq_right_inv (show (Ju : Matrix (Fin m) (Fin m) K) * Jm K m = 1 from j)]
  rw [e] at h
  rw [h]
  simp [adjM, Matrix.charpoly_transpose, Matrix.charpoly_map]

/-- `a X (J a† J) = X` has only the trivial solution when `UReg σ (charpoly a)` -/
theorem hU_of_ureg (σ : K →+* K) (a : GL (Fin m) K) (f : K[X])
    (hf : (a : Matrix (Fin m) (Fin m) K).charpoly = f) (hur : UReg σ f)
    (X : Matrix (Fin m) (Fin m) K)
    (h : (a : Matrix (Fin m) (Fin m) K) * X *
      (Jm K m * adjM σ (a : Matrix (Fin m) (Fin m) K) * Jm K m) = X) : X = 0 := by
  have hT : IsUnit (Jm K m * adjM σ (a : Matrix (Fin m) (Fin m) K) * Jm K m) :=
    isUnit_twist _ a.isUnit
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hT
  have hX : X * (Jm K m * adjM σ (a : Matrix (Fin m) (Fin m) K) * Jm K m)⁻¹ =
      (a : Matrix (Fin m) (Fin m) K) * X := by
    calc _ = ((a : Matrix (Fin m) (Fin m) K) * X *
          (Jm K m * adjM σ (a : Matrix (Fin m) (Fin m) K) * Jm K m)) *
          (Jm K m * adjM σ (a : Matrix (Fin m) (Fin m) K) * Jm K m)⁻¹ := by rw [h]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  have hcop : IsCoprime (Jm K m * adjM σ (a : Matrix (Fin m) (Fin m) K) * Jm K m)⁻¹.charpoly
      (a : Matrix (Fin m) (Fin m) K).charpoly := by
    rw [charpoly_inv_eq_frev _ hT, charpoly_twist, hf]
    exact (show IsCoprime f (frev (f.map σ)) from hur).symm
  exact sylvester_zero _ _ X hcop hX

/-- the `V`-side condition, for `b = a⁻¹ l` with `charpoly b = frev f` -/
theorem hV_of_ureg (σ : K →+* K) (a l : GL (Fin m) K) (f : K[X]) (hfm : f.Monic)
    (hf0 : f.coeff 0 ≠ 0) (hf : ((a⁻¹ * l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly = frev f)
    (hur : UReg σ f) (Y : Matrix (Fin m) (Fin m) K)
    (h : (Jm K m * adjM σ (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Y *
      (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = Y) : Y = 0 := by
  set b : GL (Fin m) K := a⁻¹ * l with hb
  have hBc : (((b⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K) = (b : Matrix (Fin m) (Fin m) K)⁻¹ :=
    Matrix.coe_units_inv b
  have hBch : ((b⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly = f := by
    rw [hBc, charpoly_inv_eq_frev _ b.isUnit, hf, frev_frev f hfm hf0]
  have hT : IsUnit (Jm K m * adjM σ ((b⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) :=
    isUnit_twist _ (b⁻¹).isUnit
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hT
  have hY : Y * ((b⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      (Jm K m * adjM σ ((b⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m)⁻¹ * Y := by
    calc _ = (Jm K m * adjM σ ((b⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m)⁻¹ *
          ((Jm K m * adjM σ ((b⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Y *
            ((b⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
              Matrix.one_mul]
      _ = _ := by rw [h]
  have hcop : IsCoprime ((b⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly
      (Jm K m * adjM σ ((b⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m)⁻¹.charpoly := by
    rw [charpoly_inv_eq_frev _ hT, charpoly_twist, hBch]
    exact show IsCoprime f (frev (f.map σ)) from hur
  exact sylvester_zero _ _ Y hcop hY

theorem det_sub_one_a (σ : K →+* K) (a : GL (Fin m) K) (f : K[X])
    (hf : (a : Matrix (Fin m) (Fin m) K).charpoly = f) (hur : UReg σ f) :
    ((a : Matrix (Fin m) (Fin m) K) - 1).det ≠ 0 := by
  apply det_sub_one_of_eval
  rw [hf]
  exact eval_one_ne_zero_of_ureg σ f hur (hf ▸ charpoly_coeff_zero_ne _ a.isUnit)

theorem det_sub_one_b (σ : K →+* K) (a l : GL (Fin m) K) (f : K[X]) (hfm : f.Monic)
    (hf0 : f.coeff 0 ≠ 0) (hf : ((a⁻¹ * l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly = frev f)
    (hur : UReg σ f) : (((a⁻¹ * l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1).det ≠ 0 := by
  set b : GL (Fin m) K := a⁻¹ * l with hb
  have hBc : (((b⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K) = (b : Matrix (Fin m) (Fin m) K)⁻¹ :=
    Matrix.coe_units_inv b
  have hBch : ((b⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly = f := by
    rw [hBc, charpoly_inv_eq_frev _ b.isUnit, hf, frev_frev f hfm hf0]
  have h1 : (((b⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1).det ≠ 0 := by
    apply det_sub_one_of_eval
    rw [hBch]
    exact eval_one_ne_zero_of_ureg σ f hur hf0
  have e : (b : Matrix (Fin m) (Fin m) K) - 1 =
      -((b : Matrix (Fin m) (Fin m) K) * (((b⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1)) := by
    rw [Matrix.mul_sub, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]; abel
  have hbd : (b : Matrix (Fin m) (Fin m) K).det ≠ 0 :=
    isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit)
  rw [e, Matrix.det_neg, Matrix.det_mul]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (mul_ne_zero hbd h1)

end CFSG.LeanEval.Ore.SUn.Small2
