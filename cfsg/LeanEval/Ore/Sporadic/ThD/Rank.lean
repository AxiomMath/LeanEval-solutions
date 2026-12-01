module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Certificates.Kernel.Th.Spec.Big
public import CFSG.Sporadic.Th.KernelCentJ
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Th: the rank of `x - 1` in the 248-dimensional module as a conjugacy invariant

`fixRk g = rank (M_g - 1)`, `M_g` the image of `g` under `thEquivJ`.  `rank_pkMat_of_cert` certifies
`rank (pkMat M) = r` from packed matrices `P, Pi, Q, Qi` with `P Pi = 1`, `Q Qi = 1`,
`P M Q = diag(1^r 0^(248-r))` (three `mulB` calls in the kernel).
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.Th.Spec CFSG.Sporadic.Th

theorem hk0 : constsOK (rep 1 256 248) (2 ^ 248 - 1) (tmask 0) (tmask 1) (tmask 2) (tmask 3)
    (tmask 4) (tmask 5) (tmask 6) (tmask 7) upper (rep 1 257 248) (rep 1 257 248) = true := by
  decide +kernel

theorem testBit_rep_one' (s : ℕ) (n b : ℕ) :
    (rep 1 s n).testBit b = true ↔ ∃ t < n, b = s * t := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    have e : rep 1 s (n + 1) = rep 1 s n ||| (1 <<< (s * n)) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq]
    constructor
    · rintro (⟨t, ht, rfl⟩ | h)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨n, by omega, h.symm⟩
    · rintro ⟨t, ht, rfl⟩
      by_cases h : t < n
      · exact Or.inl ⟨t, h, rfl⟩
      · right; have : t = n := by omega
        subst this; rfl

theorem pkMat_rep257 (r : ℕ) (hr : r ≤ 248) :
    pkMat (rep 1 257 r) = Matrix.diagonal (fun i : Fin 248 => if i.val < r then (1 : ZMod 2) else 0) := by
  ext i j
  rw [pkMat_apply, Matrix.diagonal_apply]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i = j
  · subst h
    by_cases hlt : i.val < r
    · have : (rep 1 257 r).testBit (256 * i.val + i.val) = true :=
        (testBit_rep_one' 257 r _).2 ⟨i.val, hlt, by omega⟩
      simp [this, hlt]
    · have : (rep 1 257 r).testBit (256 * i.val + i.val) = false := by
        rw [Bool.eq_false_iff]
        intro hb
        obtain ⟨t, ht, e⟩ := (testBit_rep_one' 257 r _).1 hb
        omega
      simp [this, hlt]
  · have : (rep 1 257 r).testBit (256 * i.val + j.val) = false := by
      rw [Bool.eq_false_iff]
      intro hb
      obtain ⟨t, ht, e⟩ := (testBit_rep_one' 257 r _).1 hb
      exact h (Fin.ext (by omega))
    simp [h, this]

theorem rank_diag257 (r : ℕ) (hr : r ≤ 248) : (pkMat (rep 1 257 r)).rank = r := by
  rw [pkMat_rep257 r hr, Matrix.rank_diagonal]
  have : Fintype.card {i : Fin 248 // (if i.val < r then (1 : ZMod 2) else 0) ≠ 0} = r := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun i : Fin 248 => (if i.val < r then (1 : ZMod 2) else 0) ≠ 0) =
        Finset.univ.filter fun i : Fin 248 => i.val < r := by
      ext i; simp
    rw [this]
    simp [Fin.card_filter_val_lt, hr]
  exact this

/-- Rank certificate: `P M Q = diag(1^r 0^(248-r))` with `P`, `Q` invertible. -/
theorem rank_pkMat_of_cert {M P Pi Q Qi r : ℕ} (hr : r ≤ 248)
    (h1 : mulB (rep 1 256 248) (2 ^ 248 - 1) P Pi = rep 1 257 248)
    (h2 : mulB (rep 1 256 248) (2 ^ 248 - 1) Q Qi = rep 1 257 248)
    (h3 : mulB (rep 1 256 248) (2 ^ 248 - 1) (mulB (rep 1 256 248) (2 ^ 248 - 1) P M) Q =
      rep 1 257 r) : (pkMat M).rank = r := by
  have e1 := congrArg pkMat h1
  have e2 := congrArg pkMat h2
  have e3 := congrArg pkMat h3
  rw [pkMat_mulB hk0, pkMat_one hk0] at e1 e2
  rw [pkMat_mulB hk0, pkMat_mulB hk0] at e3
  have hP : IsUnit (pkMat P).det := Matrix.isUnit_det_of_right_inverse e1
  have hQ : IsUnit (pkMat Q).det := Matrix.isUnit_det_of_right_inverse e2
  rw [← rank_diag257 r hr, ← e3, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQ,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP]

open CFSG.Blueprint.NativeSporadic in
local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

/-- Rank of `g - 1` in the 248-dimensional module. -/
@[expose] noncomputable def fixRk (g : CFSG.Blueprint.NativeSporadic.Th) : ℕ := (𝕄 (thEquivJ g) - 1).rank

theorem fixRk_conj {a b : CFSG.Blueprint.NativeSporadic.Th} (h : IsConj a b) : fixRk a = fixRk b := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have hb : thEquivJ b = thEquivJ c * thEquivJ a * (thEquivJ c)⁻¹ := by
    rw [← hc]; simp
  unfold fixRk
  rw [hb]
  set U : GL (Fin 248) (ZMod 2) := (thEquivJ c : J).val
  set X : GL (Fin 248) (ZMod 2) := (thEquivJ a : J).val
  have hUU : (U : Matrix (Fin 248) (Fin 248) (ZMod 2)) * ((U⁻¹ : GL (Fin 248) (ZMod 2)) :
      Matrix (Fin 248) (Fin 248) (ZMod 2)) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hUU' : ((U⁻¹ : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2)) *
      (U : Matrix (Fin 248) (Fin 248) (ZMod 2)) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hm : (𝕄 (thEquivJ c * thEquivJ a * (thEquivJ c)⁻¹)) =
      (U : Matrix _ _ _) * (X : Matrix _ _ _) * ((U⁻¹ : GL _ _) : Matrix _ _ _) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
    rfl
  have hsub : (𝕄 (thEquivJ c * thEquivJ a * (thEquivJ c)⁻¹)) - 1 =
      (U : Matrix _ _ _) * ((X : Matrix _ _ _) - 1) * ((U⁻¹ : GL _ _) : Matrix _ _ _) := by
    rw [hm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
  rw [hsub, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse hUU),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_right_inverse hUU)]

theorem matrix_conj_pow (U V Y : Matrix (Fin 248) (Fin 248) (ZMod 2)) (h1 : U * V = 1)
    (h2 : V * U = 1) : ∀ k : ℕ, (U * Y * V) ^ k = U * Y ^ k * V
  | 0 => by simp [h1]
  | k + 1 => by
    rw [pow_succ, matrix_conj_pow U V Y h1 h2 k, pow_succ]
    calc U * Y ^ k * V * (U * Y * V) = U * Y ^ k * (V * U) * Y * V := by
          simp only [Matrix.mul_assoc]
      _ = U * (Y ^ k * Y) * V := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Rank of `(g - 1)^n` in the 248-dimensional module (Jordan-type refinement of `fixRk`). -/
@[expose] noncomputable def fixRkN (g : CFSG.Blueprint.NativeSporadic.Th) (n : ℕ) : ℕ :=
  ((𝕄 (thEquivJ g) - 1) ^ n).rank

theorem fixRkN_one (g : CFSG.Blueprint.NativeSporadic.Th) : fixRkN g 1 = fixRk g := by
  simp [fixRkN, fixRk]

theorem fixRkN_conj {a b : CFSG.Blueprint.NativeSporadic.Th} (h : IsConj a b) (n : ℕ) :
    fixRkN a n = fixRkN b n := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have hb : thEquivJ b = thEquivJ c * thEquivJ a * (thEquivJ c)⁻¹ := by
    rw [← hc]; simp
  unfold fixRkN
  rw [hb]
  set U : GL (Fin 248) (ZMod 2) := (thEquivJ c : J).val
  set X : GL (Fin 248) (ZMod 2) := (thEquivJ a : J).val
  have hUU : (U : Matrix (Fin 248) (Fin 248) (ZMod 2)) * ((U⁻¹ : GL (Fin 248) (ZMod 2)) :
      Matrix (Fin 248) (Fin 248) (ZMod 2)) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hUU' : ((U⁻¹ : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2)) *
      (U : Matrix (Fin 248) (Fin 248) (ZMod 2)) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hm : (𝕄 (thEquivJ c * thEquivJ a * (thEquivJ c)⁻¹)) =
      (U : Matrix _ _ _) * (X : Matrix _ _ _) * ((U⁻¹ : GL _ _) : Matrix _ _ _) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
    rfl
  have hsub : (𝕄 (thEquivJ c * thEquivJ a * (thEquivJ c)⁻¹)) - 1 =
      (U : Matrix _ _ _) * ((X : Matrix _ _ _) - 1) * ((U⁻¹ : GL _ _) : Matrix _ _ _) := by
    rw [hm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
  rw [hsub, matrix_conj_pow _ _ _ hUU hUU' n,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse hUU),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_right_inverse hUU)]

theorem not_isConj_of_fixRkN {a b : CFSG.Blueprint.NativeSporadic.Th} {n : ℕ}
    (h : fixRkN a n ≠ fixRkN b n) : ¬ IsConj a b :=
  fun hc => h (fixRkN_conj hc n)

/-- Elements with different `fixRk` are not conjugate. -/
theorem not_isConj_of_fixRk {a b : CFSG.Blueprint.NativeSporadic.Th} (h : fixRk a ≠ fixRk b) : ¬ IsConj a b :=
  fun hc => h (fixRk_conj hc)

theorem pkMat_xor (A B : ℕ) : pkMat (A ^^^ B) = pkMat A + pkMat B := by
  ext i j
  simp only [pkMat_apply, Matrix.add_apply, Nat.testBit_xor]
  cases A.testBit (256 * i.val + j.val) <;> cases B.testBit (256 * i.val + j.val) <;> decide

/-- `fixRk` of an element whose matrix is `pkMat Z`, from a rank certificate for `Z + 1`. -/
theorem fixRk_eq_of_cert {g : CFSG.Blueprint.NativeSporadic.Th} {Z : ℕ} (hz : 𝕄 (thEquivJ g) = pkMat Z)
    {P Pi Q Qi r : ℕ} (hr : r ≤ 248)
    (h1 : mulB (rep 1 256 248) (2 ^ 248 - 1) P Pi = rep 1 257 248)
    (h2 : mulB (rep 1 256 248) (2 ^ 248 - 1) Q Qi = rep 1 257 248)
    (h3 : mulB (rep 1 256 248) (2 ^ 248 - 1) (mulB (rep 1 256 248) (2 ^ 248 - 1) P
      (Z ^^^ rep 1 257 248)) Q = rep 1 257 r) : fixRk g = r := by
  have key := rank_pkMat_of_cert hr h1 h2 h3
  rw [pkMat_xor, pkMat_one hk0] at key
  unfold fixRk
  rw [hz]
  have : pkMat Z - 1 = pkMat Z + 1 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply]
    exact (by decide : ∀ x y : ZMod 2, x - y = x + y) _ _
  rw [this]
  exact key

/-- `fixRkN g 3` from a rank certificate for `(Z + 1)^3`. -/
theorem fixRkN3_eq_of_cert {g : CFSG.Blueprint.NativeSporadic.Th} {Z : ℕ}
    (hz : 𝕄 (thEquivJ g) = pkMat Z) {P Pi Q Qi r : ℕ} (hr : r ≤ 248)
    (h1 : mulB (rep 1 256 248) (2 ^ 248 - 1) P Pi = rep 1 257 248)
    (h2 : mulB (rep 1 256 248) (2 ^ 248 - 1) Q Qi = rep 1 257 248)
    (h3 : mulB (rep 1 256 248) (2 ^ 248 - 1) (mulB (rep 1 256 248) (2 ^ 248 - 1) P
      (mulB (rep 1 256 248) (2 ^ 248 - 1) (mulB (rep 1 256 248) (2 ^ 248 - 1)
        (Z ^^^ rep 1 257 248) (Z ^^^ rep 1 257 248)) (Z ^^^ rep 1 257 248))) Q = rep 1 257 r) :
    fixRkN g 3 = r := by
  have key := rank_pkMat_of_cert hr h1 h2 h3
  rw [pkMat_mulB hk0, pkMat_mulB hk0, pkMat_xor, pkMat_one hk0] at key
  unfold fixRkN
  rw [hz]
  have : pkMat Z - 1 = pkMat Z + 1 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply]
    exact (by decide : ∀ x y : ZMod 2, x - y = x + y) _ _
  rw [this, pow_three']
  exact key

end CFSG.LeanEval.Ore.ThD
