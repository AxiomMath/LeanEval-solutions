module

public import LeanEval.Ore.Lie.ReeG2.Bridge
public import CFSG.LieType.Chevalley.Braid

/-!
# Rank-two torus and Weyl action in `G₂`

The torus elements `Hh a b = h₀(a) h₁(b)` of the `G₂` root module over a commutative ring, with
multiplicativity (`Hh_mul`, `Hh_inv`), the Cartan integers, and the conjugation action of the Weyl
representatives `n₀`, `n₁` on `Hh` (`conj_n0`, …). Used to compute `W`-conjugates of the Ree torus.
-/

public section
namespace CFSG.LeanEval.Ore.ReeEval

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree

theorem eq_of_ofMul {M : Type*} [CommGroup M] {x y : M}
    (h : Additive.ofMul x = Additive.ofMul y) : x = y := Additive.ofMul.injective h

/-- Close an equation in a commutative group by passing to the additive group. -/
macro "comm_group" : tactic =>
  `(tactic| (apply eq_of_ofMul; simp only [ofMul_mul, ofMul_zpow, ofMul_inv, ofMul_pow, ofMul_one]; module))

variable (R : Type) [CommRing R]

/-- `H a b = h₀(a) h₁(b)`. -/
@[expose] noncomputable def Hh (a b : Rˣ) : (Module.End R (RootModule T2 R))ˣ :=
  torusElt T2 R I0 a * torusElt T2 R I1 b

theorem Hh_mul (a b c d : Rˣ) : Hh R a b * Hh R c d = Hh R (a * c) (b * d) := by
  unfold Hh
  rw [torusElt_mul, torusElt_mul]
  have := torusElt_mul_comm (τ := T2) (R := R) I1 I0 b c
  calc torusElt T2 R I0 a * torusElt T2 R I1 b * (torusElt T2 R I0 c * torusElt T2 R I1 d)
      = torusElt T2 R I0 a * (torusElt T2 R I1 b * torusElt T2 R I0 c) * torusElt T2 R I1 d := by
        simp only [mul_assoc]
    _ = _ := by rw [this]; simp only [mul_assoc]

theorem Hh_one : Hh R 1 1 = 1 := by simp [Hh, torusElt_one]

theorem Hh_inv (a b : Rˣ) : (Hh R a b)⁻¹ = Hh R a⁻¹ b⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [Hh_mul]; simp [Hh_one]

theorem Hh_left (a : Rˣ) : torusElt T2 R I0 a = Hh R a 1 := by simp [Hh, torusElt_one]
theorem Hh_right (b : Rˣ) : torusElt T2 R I1 b = Hh R 1 b := by simp [Hh, torusElt_one]

theorem cartan_01 : T2.cartan I0 I1 = -1 := by decide +kernel
theorem cartan_10 : T2.cartan I1 I0 = -3 := by decide +kernel
theorem cartan_00 : T2.cartan I0 I0 = 2 := by decide +kernel
theorem cartan_11 : T2.cartan I1 I1 = 2 := by decide +kernel

theorem conj_n0 (a b : Rˣ) :
    weylElt T2 R I0 1 * Hh R a b * (weylElt T2 R I0 1)⁻¹ = Hh R (a⁻¹ * b ^ 3) b := by
  have e0 := weylElt_one_mul_torusElt_mul_inv T2 R I0 I0 a
  have e1 := weylElt_one_mul_torusElt_mul_inv T2 R I0 I1 b
  rw [cartan_00] at e0
  rw [cartan_10] at e1
  have : weylElt T2 R I0 1 * Hh R a b * (weylElt T2 R I0 1)⁻¹ =
      (weylElt T2 R I0 1 * torusElt T2 R I0 a * (weylElt T2 R I0 1)⁻¹) *
      (weylElt T2 R I0 1 * torusElt T2 R I1 b * (weylElt T2 R I0 1)⁻¹) := by
    unfold Hh; group
  rw [this, e0, e1, Hh_left, Hh_left, Hh_right, Hh_left, Hh_mul, Hh_mul]
  rw [Hh_mul]
  congr 1 <;> comm_group

theorem conj_n1 (a b : Rˣ) :
    weylElt T2 R I1 1 * Hh R a b * (weylElt T2 R I1 1)⁻¹ = Hh R a (a * b⁻¹) := by
  have e0 := weylElt_one_mul_torusElt_mul_inv T2 R I1 I0 a
  have e1 := weylElt_one_mul_torusElt_mul_inv T2 R I1 I1 b
  rw [cartan_01] at e0
  rw [cartan_11] at e1
  have E0 : weylElt T2 R I1 1 * torusElt T2 R I0 a * (weylElt T2 R I1 1)⁻¹ = Hh R a a := by
    rw [e0, Hh_left, Hh_right, Hh_mul]
    congr 1 <;> comm_group
  have E1 : weylElt T2 R I1 1 * torusElt T2 R I1 b * (weylElt T2 R I1 1)⁻¹ = Hh R 1 b⁻¹ := by
    rw [e1, Hh_right, Hh_right, Hh_mul]
    congr 1 <;> comm_group
  have : weylElt T2 R I1 1 * Hh R a b * (weylElt T2 R I1 1)⁻¹ =
      (weylElt T2 R I1 1 * torusElt T2 R I0 a * (weylElt T2 R I1 1)⁻¹) *
      (weylElt T2 R I1 1 * torusElt T2 R I1 b * (weylElt T2 R I1 1)⁻¹) := by
    unfold Hh; group
  rw [this, E0, E1, Hh_mul]
  congr 1 <;> comm_group

theorem conjchain {G : Type*} [Group G] (n0 n1 X : G) :
    n0 * n1 * n0 * n1 * n0 * n1 * X * (n0 * n1 * n0 * n1 * n0 * n1)⁻¹ =
      n0 * n1 * n0 * n1 * n0 * (n1 * X * n1⁻¹) * n0⁻¹ * n1⁻¹ * n0⁻¹ * n1⁻¹ * n0⁻¹ := by
  group

/-- The longest Weyl element inverts the Ree torus. -/
theorem conj_W_Hh (a b : Rˣ) :
    wordU R Wd * Hh R a b * (wordU R Wd)⁻¹ = Hh R a⁻¹ b⁻¹ := by
  have hW : wordU R Wd = weylElt T2 R I0 1 * weylElt T2 R I1 1 * weylElt T2 R I0 1 *
      weylElt T2 R I1 1 * weylElt T2 R I0 1 * weylElt T2 R I1 1 := by
    simp [wordU, Wd, letterU, mul_assoc]
  have nest : ∀ {G : Type} [Group G] (n0 n1 X : G),
      n0 * n1 * n0 * n1 * n0 * n1 * X * (n0 * n1 * n0 * n1 * n0 * n1)⁻¹ =
        n0 * (n1 * (n0 * (n1 * (n0 * (n1 * X * n1⁻¹) * n0⁻¹) * n1⁻¹) * n0⁻¹) * n1⁻¹) * n0⁻¹ := by
    intros; group
  rw [hW, nest, conj_n1, conj_n0, conj_n1, conj_n0, conj_n1, conj_n0]
  congr 1 <;> comm_group

end CFSG.LeanEval.Ore.ReeEval
