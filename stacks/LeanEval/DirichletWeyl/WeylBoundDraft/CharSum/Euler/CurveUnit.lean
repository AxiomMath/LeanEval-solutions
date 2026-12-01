module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Fibre
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Polynomial.RingDivision

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The units `w, w-1, aw-1` of the fibre curve ring and the Kummer units
`w^{b₀}(w-1)^{b₁}(aw-1)^{b₂}`

Curve transposition of `Euler/KummerUnit.lean`.  For a field `K` and `a ∈ K ∖ {0,1}`,
`famRing a = K[w][1/(w(w-1)(aw-1))]`; `curveUnit a b = ∏ uᵢ^{bᵢ}` is not an `ℓ`-th power in the
fraction field unless `ℓ ∣ bᵢ` for all `i` (`not_pow_curveUnit`; root multiplicities at
`0, 1, a⁻¹`).
-/

@[expose] public noncomputable section

open Polynomial

local notation "𝐗" => Polynomial.X

namespace DirichletWeylBound.CharSum

section Poly

variable {K : Type*} [Field K]

theorem rootMultiplicity_pow_of_ne_zero {p : K[X]} (hp : p ≠ 0) (x : K) (n : ℕ) :
    rootMultiplicity x (p ^ n) = n * rootMultiplicity x p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih]; ring

/-- Root multiplicity of `u (𝐗 - r₀)^{e₀} (𝐗 - r₁)^{e₁} (𝐗 - r₂)^{e₂}`. -/
theorem rootMultiplicity_three_lin [DecidableEq K] {u : K} (hu : u ≠ 0) (r : Fin 3 → K)
    (e : Fin 3 → ℕ) (c : K) :
    rootMultiplicity c (C u * (𝐗 - C (r 0)) ^ e 0 * (𝐗 - C (r 1)) ^ e 1 * (𝐗 - C (r 2)) ^ e 2) =
      (if c = r 0 then e 0 else 0) + (if c = r 1 then e 1 else 0) +
        (if c = r 2 then e 2 else 0) := by
  classical
  have h : ∀ i : Fin 3, (𝐗 - C (r i)) ^ e i ≠ 0 := fun i => pow_ne_zero _ (X_sub_C_ne_zero _)
  have hl : ∀ i : Fin 3, rootMultiplicity c ((𝐗 - C (r i)) ^ e i) = if c = r i then e i else 0 := by
    intro i
    rw [rootMultiplicity_pow_of_ne_zero (X_sub_C_ne_zero _), rootMultiplicity_X_sub_C]
    split_ifs <;> simp
  have hC : C u ≠ 0 := by simpa using hu
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hC (h 0)) (h 1)) (h 2)),
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hC (h 0)) (h 1)),
    rootMultiplicity_mul (mul_ne_zero hC (h 0)), rootMultiplicity_C, hl, hl, hl]
  simp

/-- If `P^ℓ = Q^ℓ · w^{b₀}(w-1)^{b₁}(aw-1)^{b₂}` in `K[w]`, then `ℓ ∣ bᵢ`. -/
theorem dvd_of_pow_eq_curve {a : K} (ha0 : a ≠ 0) (ha1 : a ≠ 1) {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    {P Q : K[X]} (hQ : Q ≠ 0) (b : Fin 3 → ℕ)
    (h : P ^ ℓ = Q ^ ℓ * (𝐗 ^ b 0 * (𝐗 - 1) ^ b 1 * (C a * 𝐗 - 1) ^ b 2)) : ∀ i, ℓ ∣ b i := by
  classical
  set r : Fin 3 → K := ![0, 1, a⁻¹] with hr
  have hform : (𝐗 ^ b 0 * (𝐗 - 1) ^ b 1 * (C a * 𝐗 - 1) ^ b 2 : K[X]) =
      C (a ^ b 2) * (𝐗 - C (r 0)) ^ b 0 * (𝐗 - C (r 1)) ^ b 1 * (𝐗 - C (r 2)) ^ b 2 := by
    have h2 : (C a * 𝐗 - 1 : K[X]) = C a * (𝐗 - C a⁻¹) := by
      rw [mul_sub, ← C_mul, mul_inv_cancel₀ ha0, C_1]
    simp only [hr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h2, mul_pow, C_0,
      C_1, sub_zero, map_pow]
    ring
  have hG0 : (𝐗 ^ b 0 * (𝐗 - 1) ^ b 1 * (C a * 𝐗 - 1) ^ b 2 : K[X]) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ ?_)) (pow_ne_zero _ ?_)
    · simpa using X_sub_C_ne_zero (1 : K)
    · intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp at this
  have hP : P ≠ 0 := by
    intro hP0
    rw [hP0, zero_pow hℓ] at h
    exact mul_ne_zero (pow_ne_zero _ hQ) hG0 h.symm
  have key : ∀ c : K, ℓ ∣ rootMultiplicity c
      (𝐗 ^ b 0 * (𝐗 - 1) ^ b 1 * (C a * 𝐗 - 1) ^ b 2 : K[X]) := by
    intro c
    have h1 := congrArg (rootMultiplicity c) h
    rw [rootMultiplicity_pow_of_ne_zero hP, rootMultiplicity_mul
      (mul_ne_zero (pow_ne_zero _ hQ) hG0),
      rootMultiplicity_pow_of_ne_zero hQ] at h1
    exact ⟨rootMultiplicity c P - rootMultiplicity c Q, by
      rw [Nat.mul_sub]; omega⟩
  have hu : a ^ b 2 ≠ 0 := pow_ne_zero _ ha0
  have h01 : (0 : K) ≠ 1 := zero_ne_one
  have h0a : (0 : K) ≠ a⁻¹ := (inv_ne_zero ha0).symm
  have h1a : (1 : K) ≠ a⁻¹ := fun h => ha1 (by simpa using h.symm)
  intro i
  fin_cases i
  · have := key 0
    rw [hform, rootMultiplicity_three_lin hu] at this
    simpa [hr, h01, h0a] using this
  · have := key 1
    rw [hform, rootMultiplicity_three_lin hu] at this
    simpa [hr, h01.symm, h1a] using this
  · have := key a⁻¹
    rw [hform, rootMultiplicity_three_lin hu] at this
    simpa [hr, h0a.symm, h1a.symm] using this

end Poly

section Unit

variable {K : Type*} [Field K] (a : K)

instance isDomain_famRing (a : K) : IsDomain (famRing a) :=
  IsLocalization.isDomain_localization (M := Submonoid.powers (fibrePoly a))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (fibrePoly_ne_zero a))

/-- The coordinate `w` of the fibre curve ring. -/
def curveW : famRing a := algebraMap K[X] (famRing a) 𝐗

/-- The three factors `w, w-1, aw-1` of the fibre curve ring. -/
def curveFac (i : Fin 3) : famRing a :=
  ![curveW a, curveW a - 1, algebraMap K (famRing a) a * curveW a - 1] i

theorem isUnit_curveFac (i : Fin 3) : IsUnit (curveFac a i) := by
  have hu : IsUnit (algebraMap K[X] (famRing a) (fibrePoly a)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have h : algebraMap K[X] (famRing a) (fibrePoly a) =
      curveW a * (curveW a - 1) * (algebraMap K (famRing a) a * curveW a - 1) := by
    simp [fibrePoly, curveW, algebraMap_C_famRing]
  rw [h] at hu
  simp only [IsUnit.mul_iff] at hu
  obtain ⟨⟨h0, h1⟩, h2⟩ := hu
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The Kummer unit `w^{b₀}(w-1)^{b₁}(aw-1)^{b₂}` of the fibre curve ring. -/
def curveUnit (b : Fin 3 → ℕ) : (famRing a)ˣ := ∏ i, (isUnit_curveFac a i).unit ^ b i

variable {a}

/-- A `L`-point `w` of the fibre curve evaluates `curveUnit a b` to `∏ fᵢ(w)^{bᵢ}`. -/
theorem eval_curveUnit (b : Fin 3 → ℕ) {L : Type*} [Field L] [Algebra K L]
    (φ : famRing a →ₐ[K] L) :
    φ ((curveUnit a b : (famRing a)ˣ) : famRing a) =
      ∏ i, (![(famPointsEquiv a φ).1, (famPointsEquiv a φ).1 - 1,
        algebraMap K L a * (famPointsEquiv a φ).1 - 1] i) ^ b i := by
  simp only [curveUnit, Units.coe_prod, Units.val_pow_eq_pow_val, map_prod, map_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  have e1 : φ (curveW a) = (famPointsEquiv a φ).1 := rfl
  fin_cases i <;> simp [curveFac, e1]

variable (a) in
/-- **The Kummer unit is not an `ℓ`-th power** in `Frac (famRing a)` unless `ℓ ∣ bᵢ` for all `i`
(`a ≠ 0, 1`: the three factors are pairwise non-associate primes of `K[w]`). -/
theorem not_pow_curveUnit (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ℓ : ℕ) (hℓ : ℓ.Prime) (b : Fin 3 → ℕ)
    (hb : ¬ ∀ i, ℓ ∣ b i) (v : FractionRing (famRing a)) :
    v ^ ℓ ≠ algebraMap (famRing a) (FractionRing (famRing a))
      ((curveUnit a b : (famRing a)ˣ) : famRing a) := by
  intro hv
  have hinjK : Function.Injective (algebraMap K[X] (RatFunc K)) := IsFractionRing.injective _ _
  have hg : ∀ y : Submonoid.powers (fibrePoly a), IsUnit (algebraMap K[X] (RatFunc K) y) := by
    rintro ⟨_, n, rfl⟩
    have hne : algebraMap K[X] (RatFunc K) (fibrePoly a) ≠ 0 :=
      (map_ne_zero_iff _ hinjK).2 (fibrePoly_ne_zero a)
    simpa using (isUnit_iff_ne_zero.2 hne).pow n
  let ι : famRing a →+* RatFunc K :=
    IsLocalization.lift (M := Submonoid.powers (fibrePoly a)) hg
  have hι : ∀ y : K[X], ι (algebraMap K[X] (famRing a) y) = algebraMap K[X] (RatFunc K) y :=
    fun y => IsLocalization.lift_eq hg y
  have hιinj : Function.Injective ι := by
    rw [IsLocalization.lift_injective_iff]
    intro x y
    exact ⟨fun h => by simpa [hι] using congrArg ι h, fun h => by rw [hinjK h]⟩
  let ψ : FractionRing (famRing a) →+* RatFunc K := IsFractionRing.lift (A := famRing a)
    (K := FractionRing (famRing a)) hιinj
  have hψ : ∀ y, ψ (algebraMap (famRing a) (FractionRing (famRing a)) y) = ι y :=
    fun y => IsFractionRing.lift_algebraMap (A := famRing a) (K := FractionRing (famRing a)) hιinj y
  have h1 := congrArg ψ hv
  rw [map_pow, hψ] at h1
  have hιK : ι (algebraMap K (famRing a) a) = algebraMap K[X] (RatFunc K) (C a) := by
    rw [← algebraMap_C_famRing a a, hι]
  have hU : ι ((curveUnit a b : (famRing a)ˣ) : famRing a) = algebraMap K[X] (RatFunc K)
      (𝐗 ^ b 0 * (𝐗 - 1) ^ b 1 * (C a * 𝐗 - 1) ^ b 2) := by
    simp only [curveUnit, Units.coe_prod, Units.val_pow_eq_pow_val, map_prod, map_pow]
    simp only [Fin.prod_univ_three, curveFac, curveW, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, IsUnit.unit_spec,
      map_sub, map_one, map_mul, hι, hιK]
    simp
  rw [hU] at h1
  obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := K[X]) (ψ v)
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hd0' : algebraMap K[X] (RatFunc K) d ≠ 0 := (map_ne_zero_iff _ hinjK).2 hd0
  rw [← hnd, div_pow, div_eq_iff (pow_ne_zero _ hd0')] at h1
  have h2 : algebraMap K[X] (RatFunc K) (n ^ ℓ) = algebraMap K[X] (RatFunc K)
      (d ^ ℓ * (𝐗 ^ b 0 * (𝐗 - 1) ^ b 1 * (C a * 𝐗 - 1) ^ b 2)) := by
    rw [map_pow, h1, map_mul (algebraMap K[X] (RatFunc K)) (d ^ ℓ), map_pow]; ring
  exact hb (dvd_of_pow_eq_curve ha0 ha1 hℓ.ne_zero hd0 b
    (hinjK h2))

end Unit

end DirichletWeylBound.CharSum
