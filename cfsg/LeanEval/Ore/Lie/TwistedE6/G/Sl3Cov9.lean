module

public import LeanEval.Ore.Lie.TwistedE6.G.M3
public import LeanEval.Ore.Lie.TwistedE6.G.GF9c

/-!
# `SL₃(F₉)` class-product cover: the kernel-checked witness check

`CovAt c e T`: `T = (P c P⁻¹)(Q e Q⁻¹)` with `P, Q ∈ SL₃(F₉)` (as `M3 GF9`, inverse = adjugate).
`chk c e Ke T n` decodes `P` from the code `n` and *computes* `Q` from `Y = (P c P⁻¹)⁻¹ T` as
`Q = λ · [e₁ | Y e₁ | Y² e₁] · Ke⁻¹` (`Ke = [v | e v | e² v]` for a cyclic vector of `e`), and checks
`T = X Y`, `det P = det Q = 1`, `Q e = Y Q`.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open M3

namespace GF9

@[expose] def ofN (n : ℕ) : GF9 := ⟨⟨n % 9, Nat.mod_lt _ (by norm_num)⟩⟩

end GF9

@[expose] def M3.decEq {R : Type*} [DecidableEq R] (X Y : M3 R) : Decidable (X = Y) :=
  if h : X.a00 = Y.a00 ∧ X.a01 = Y.a01 ∧ X.a02 = Y.a02 ∧ X.a10 = Y.a10 ∧ X.a11 = Y.a11 ∧
      X.a12 = Y.a12 ∧ X.a20 = Y.a20 ∧ X.a21 = Y.a21 ∧ X.a22 = Y.a22 then
    isTrue (by
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      cases X; cases Y; simp_all)
  else isFalse (fun e => h (by subst e; simp))

instance {R : Type*} [DecidableEq R] : DecidableEq (M3 R) := M3.decEq

/-- `P` from a base-9 code (row-major) -/
@[expose] def unpack (n : ℕ) : M3 GF9 :=
  ⟨GF9.ofN (n / 43046721), GF9.ofN (n / 4782969), GF9.ofN (n / 531441), GF9.ofN (n / 59049),
    GF9.ofN (n / 6561), GF9.ofN (n / 729), GF9.ofN (n / 81), GF9.ofN (n / 9), GF9.ofN n⟩

@[expose] def smul3 (r : GF9) (X : M3 GF9) : M3 GF9 :=
  ⟨r * X.a00, r * X.a01, r * X.a02, r * X.a10, r * X.a11, r * X.a12, r * X.a20, r * X.a21, r * X.a22⟩

/-- `[e₁ | Y e₁ | Y² e₁]` -/
@[expose] def cycK (Y : M3 GF9) : M3 GF9 :=
  let Y2 := mul3 Y Y
  ⟨1, Y.a00, Y2.a00, 0, Y.a10, Y2.a10, 0, Y.a20, Y2.a20⟩

/-- the cube root of `d` among the nonzero elements, `0` if none -/
@[expose] def cbrt (d : GF9) : GF9 :=
  ((List.range 8).map fun a => GF9.ofN (a + 1)).find? (fun l => decide (l * l * l = d)) |>.getD 0

@[expose] def CovAt (c e T : M3 GF9) : Prop :=
  ∃ P Q : M3 GF9, det3 P = 1 ∧ det3 Q = 1 ∧
    T = mul3 (mul3 P (mul3 c (adj3 P))) (mul3 Q (mul3 e (adj3 Q)))

/-- `Y = (P c P⁻¹)⁻¹ T` -/
@[expose] def Ycomp (P c T : M3 GF9) : M3 GF9 := mul3 P (mul3 (adj3 c) (mul3 (adj3 P) T))

/-- the computed conjugator `Q` -/
@[expose] def Qcomp (Ke Y : M3 GF9) : M3 GF9 :=
  let K := cycK Y
  smul3 (cbrt (det3 Ke * (det3 K)⁻¹) * (det3 Ke)⁻¹) (mul3 K (adj3 Ke))

/-- the check for one shape `T` and one code -/
@[expose] def chk (c e Ke T : M3 GF9) (n : ℕ) : Bool :=
  let P := unpack n
  let Y := Ycomp P c T
  let Q := Qcomp Ke Y
  decide (det3 P = 1 ∧ det3 c = 1 ∧ det3 Q = 1 ∧ mul3 (mul3 P (mul3 c (adj3 P))) Y = T ∧
    mul3 Q e = mul3 Y Q)

theorem M3.toMat_injective' {R : Type*} [CommRing R] : Function.Injective (M3.toMat : M3 R → _) := by
  intro X Y h
  have h1 : ∀ Z : M3 R, M3.ofMat (M3.toMat Z) = Z := fun Z => by cases Z; rfl
  rw [← h1 X, ← h1 Y, h]

theorem mul3_adj_of_det {R : Type*} [CommRing R] (X : M3 R) (h : M3.det3 X = 1) :
    M3.mul3 X (M3.adj3 X) = ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩ := by
  apply M3.toMat_injective'
  rw [M3.toMat_mul, M3.toMat_mul_adj, h]
  ext i j; fin_cases i <;> fin_cases j <;> simp [M3.toMat, Matrix.one_apply]

theorem mul3_one' {R : Type*} [CommRing R] (X : M3 R) :
    M3.mul3 X ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩ = X := by
  apply M3.toMat_injective'
  rw [M3.toMat_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [M3.toMat, Matrix.mul_apply, Fin.sum_univ_three]

theorem mul3_assoc' {R : Type*} [CommRing R] (X Y Z : M3 R) :
    M3.mul3 (M3.mul3 X Y) Z = M3.mul3 X (M3.mul3 Y Z) := by
  apply M3.toMat_injective'
  simp only [M3.toMat_mul, Matrix.mul_assoc]

theorem chk_sound {c e Ke T : M3 GF9} {n : ℕ} (h : chk c e Ke T n = true) : CovAt c e T := by
  unfold chk at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hP, hc, hQ, hXY, hQe⟩ := h
  refine ⟨unpack n, Qcomp Ke (Ycomp (unpack n) c T), hP, hQ, ?_⟩
  generalize Qcomp Ke (Ycomp (unpack n) c T) = Q at *
  generalize Ycomp (unpack n) c T = Y at *
  have hY : Y = mul3 Q (mul3 e (adj3 Q)) := by
    rw [← mul3_assoc', hQe, mul3_assoc', mul3_adj_of_det Q hQ, mul3_one']
  rw [← hY]; exact hXY.symm

end CFSG.LeanEval.Ore.TwistedE6Core
