module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.ArrangementScheme
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.ChiPointCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.LiftedSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The units `r, 1-r, w, w-1, rw-1` of the arrangement ring and the Kummer units `∏ uᵢ^{bᵢ}`

(notes/CS-E3.md §2.1.)  For `A = k[r,w][1/Δ]` (`arrangementRing k`) the five factors of `Δ` are
units. For `b : Fin 5 → ℕ` we put `unitProd k b = ∏ uᵢ^{bᵢ} ∈ Aˣ`; a `K`-point `x` of `Spec A`
evaluates it to `∏ (unitFactor x i)^{bᵢ}` (`eval_unitProd`).  The unit `unitProd k b` is not an
`ℓ`-th power in `Frac A` unless `ℓ ∣ bᵢ` for all `i` (`not_pow_unitProd`; UFD argument), which gives
the irreducibility of the Kummer covers `t^D = unitProd k b`.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace DirichletWeylBound.CharSum

variable (k : Type) [Field k]

/-- The coordinate `r` of the arrangement ring. -/
def arrR : arrangementRing k := algebraMap (MvPolynomial (Fin 2) k) (arrangementRing k) (X 0)

/-- The coordinate `w` of the arrangement ring. -/
def arrW : arrangementRing k := algebraMap (MvPolynomial (Fin 2) k) (arrangementRing k) (X 1)

/-- The five factors `r, 1-r, w, w-1, rw-1` of the arrangement polynomial. -/
def arrFactor (i : Fin 5) : arrangementRing k :=
  ![arrR k, 1 - arrR k, arrW k, arrW k - 1, arrR k * arrW k - 1] i

theorem isUnit_arrFactor (i : Fin 5) : IsUnit (arrFactor k i) := by
  have hu : IsUnit (algebraMap (MvPolynomial (Fin 2) k) (arrangementRing k) (arrangementPoly k)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have h : algebraMap (MvPolynomial (Fin 2) k) (arrangementRing k) (arrangementPoly k) =
      arrR k * (arrR k - 1) * arrW k * (arrW k - 1) * (arrR k * arrW k - 1) := by
    simp [arrangementPoly, arrR, arrW]
  rw [h] at hu
  simp only [IsUnit.mul_iff] at hu
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hu
  fin_cases i
  · exact h0
  · have e : arrFactor k 1 = -(arrR k - 1) := by simp [arrFactor]
    change IsUnit (arrFactor k 1)
    rw [e]; exact h1.neg
  · exact h2
  · exact h3
  · exact h4

/-- The five units `r, 1-r, w, w-1, rw-1` of the arrangement ring. -/
def arrUnit (i : Fin 5) : (arrangementRing k)ˣ := (isUnit_arrFactor k i).unit

/-- The Kummer unit `∏ uᵢ^{bᵢ}`. -/
def unitProd (b : Fin 5 → ℕ) : (arrangementRing k)ˣ := ∏ i, arrUnit k i ^ b i

variable {k}

/-- A `K`-point of the arrangement ring evaluates `unitProd k b` to `∏ (unitFactor x i)^{bᵢ}`. -/
theorem eval_unitProd (b : Fin 5 → ℕ) {K : Type*} [Field K] [Algebra k K]
    (φ : arrangementRing k →ₐ[k] K) :
    φ ((unitProd k b : (arrangementRing k)ˣ) : arrangementRing k) =
      ∏ i, (Assembly.unitFactor ((arrangementAlgHomEquiv K φ).1) i) ^ b i := by
  simp only [unitProd, Units.coe_prod, Units.val_pow_eq_pow_val, map_prod, map_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  have e1 : φ (arrR k) = (arrangementAlgHomEquiv K φ).1.1 := rfl
  have e2 : φ (arrW k) = (arrangementAlgHomEquiv K φ).1.2 := rfl
  fin_cases i <;> simp [arrUnit, arrFactor, Assembly.unitFactor, e1, e2]

variable (k)

theorem exp_unique {R : Type*} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) {x y : ℕ} {u w : R}
    (hu : ¬ p ∣ u) (hw : ¬ p ∣ w) (h : p ^ x * u = p ^ y * w) : x = y := by
  have key : ∀ x y : ℕ, ∀ u w : R, ¬ p ∣ u → x < y → p ^ x * u = p ^ y * w → False := by
    intro x y u w hu hxy h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hxy
    have hx : p ^ x ≠ 0 := pow_ne_zero _ hp.ne_zero
    have : u = p ^ (d + 1) * w := by
      apply mul_left_cancel₀ hx
      rw [h, pow_add, mul_assoc]; ring_nf
    exact hu (this ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact (key x y u w hu h1 h).elim
  · exact h1
  · exact (key y x w u hw h1 h.symm).elim

theorem dvd_of_pow_eq {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {p : R}
    (hp : Prime p) {ℓ : ℕ} (hℓ : 0 < ℓ) {a c Q : R} {e : ℕ} (hc : c ≠ 0) (hQ : ¬ p ∣ Q)
    (h : a ^ ℓ = c ^ ℓ * p ^ e * Q) : ℓ ∣ e := by
  have hQ0 : Q ≠ 0 := fun h0 => hQ (h0 ▸ dvd_zero p)
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ.ne'] at h
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hp.ne_zero)) hQ0 h.symm
  obtain ⟨m, a', ha', rfl⟩ := WfDvdMonoid.max_power_factor' ha hp.not_isUnit
  obtain ⟨n, c', hc', rfl⟩ := WfDvdMonoid.max_power_factor' hc hp.not_isUnit
  have := exp_unique hp (x := m * ℓ) (y := n * ℓ + e) (u := a' ^ ℓ) (w := c' ^ ℓ * Q)
    (fun hd => ha' (hp.dvd_of_dvd_pow hd))
    (fun hd => by
      rcases hp.dvd_or_dvd hd with hd | hd
      · exact hc' (hp.dvd_of_dvd_pow hd)
      · exact hQ hd)
    (calc p ^ (m * ℓ) * a' ^ ℓ = (p ^ m * a') ^ ℓ := by rw [mul_pow, pow_mul]
      _ = (p ^ n * c') ^ ℓ * p ^ e * Q := h
      _ = p ^ (n * ℓ + e) * (c' ^ ℓ * Q) := by rw [mul_pow, ← pow_mul, pow_add]; ring)
  exact (Nat.dvd_add_right (dvd_mul_left ℓ n)).mp (this ▸ dvd_mul_left ℓ m)

section Primes
variable (k : Type) [Field k]

/-- the five factors as polynomials -/
noncomputable def piPoly : Fin 5 → MvPolynomial (Fin 2) k :=
  ![X 0, 1 - X 0, X 1, X 1 - 1, X 0 * X 1 - 1]

theorem prime_X_sub_one : Prime (X 0 - 1 : MvPolynomial (Fin 2) k) := by
  rw [← MulEquiv.prime_iff (finSuccEquiv k 1)]
  rw [map_sub, finSuccEquiv_X_zero, map_one]
  simpa using Polynomial.prime_X_sub_C (1 : MvPolynomial (Fin 1) k)

theorem prime_X_mul_X_sub_one : Prime (X 0 * X 1 - 1 : MvPolynomial (Fin 2) k) := by
  rw [← MulEquiv.prime_iff (finSuccEquiv k 1)]
  have e : finSuccEquiv k 1 (X 0 * X 1 - 1 : MvPolynomial (Fin 2) k) =
      Polynomial.C (X 0) * Polynomial.X - 1 := by
    have h1 : finSuccEquiv k 1 (X 1 : MvPolynomial (Fin 2) k) = Polynomial.C (X 0) :=
      finSuccEquiv_X_succ (j := 0)
    rw [map_sub, map_mul, finSuccEquiv_X_zero, h1, map_one, mul_comm]
  rw [e]
  apply Irreducible.prime
  have hprim : (Polynomial.C (X 0 : MvPolynomial (Fin 1) k) * Polynomial.X - 1).IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    have := hr 0
    exact isUnit_of_dvd_one (by simpa using this)
  rw [hprim.irreducible_iff_irreducible_map_fraction_map
    (K := FractionRing (MvPolynomial (Fin 1) k))]
  apply Polynomial.irreducible_of_degree_eq_one
  have hne : algebraMap (MvPolynomial (Fin 1) k) (FractionRing (MvPolynomial (Fin 1) k))
    (X 0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero _)
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_one]
  rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;> simp [Polynomial.degree_C_mul_X hne]

theorem prime_piPoly (i : Fin 5) : Prime (piPoly k i) := by
  have hsw : ∀ q : MvPolynomial (Fin 2) k, Prime q →
      Prime (renameEquiv k (Equiv.swap (0 : Fin 2) 1) q) := fun q hq =>
    (MulEquiv.prime_iff (renameEquiv k (Equiv.swap (0 : Fin 2) 1))).2 hq
  have hX0 : Prime (X 0 : MvPolynomial (Fin 2) k) := X_prime
  have hr1 := prime_X_sub_one k
  fin_cases i
  · exact hX0
  · have : (1 - X 0 : MvPolynomial (Fin 2) k) = -(X 0 - 1) := by ring
    change Prime (1 - X 0 : MvPolynomial (Fin 2) k)
    rw [this]; exact hr1.neg
  · have := hsw _ hX0
    simp only [renameEquiv_apply, rename_X, Equiv.swap_apply_left] at this
    exact this
  · have := hsw _ hr1
    simp only [map_sub, renameEquiv_apply, rename_X, Equiv.swap_apply_left, map_one] at this
    exact this
  · exact prime_X_mul_X_sub_one k

theorem not_dvd_piPoly {i j : Fin 5} (hij : i ≠ j) : ¬ piPoly k i ∣ piPoly k j := by
  intro hd
  obtain ⟨t, ht0, ht1⟩ : ∃ t : RatFunc k, t ≠ 0 ∧ t ≠ 1 := by
    refine ⟨RatFunc.X, RatFunc.X_ne_zero, ?_⟩
    intro h
    have : (Polynomial.X : Polynomial k) = 1 := by
      apply RatFunc.algebraMap_injective k
      simpa [RatFunc.algebraMap_X] using h
    simpa using congrArg Polynomial.natDegree this
  have ht1' : t - 1 ≠ 0 := sub_ne_zero.2 ht1
  have ht1'' : 1 - t ≠ 0 := sub_ne_zero.2 ht1.symm
  have hti : t⁻¹ - 1 ≠ 0 := sub_ne_zero.2 (fun h => ht1 (inv_eq_one.1 h))
  have hti' : t⁻¹ ≠ 0 := inv_ne_zero ht0
  have key : ∀ (a b : RatFunc k), aeval (R := k) ![a, b] (piPoly k i) = 0 →
      aeval (R := k) ![a, b] (piPoly k j) = 0 := fun a b h0 => by
    obtain ⟨c, hc⟩ := hd
    rw [hc, map_mul, h0, zero_mul]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  all_goals first
    | (refine absurd (key 0 t ?_) ?_ <;> simp [piPoly, ht0, ht1'] <;> done)
    | (refine absurd (key 1 t ?_) ?_ <;> simp [piPoly, ht0, ht1'] <;> done)
    | (refine absurd (key t 0 ?_) ?_ <;> simp [piPoly, ht0, ht1''] <;> done)
    | (refine absurd (key t 1 ?_) ?_ <;> simp [piPoly, ht0, ht1', ht1''] <;> done)
    | (refine absurd (key t t⁻¹ ?_) ?_ <;> simp [piPoly, ht0, ht1'', hti, hti'])

end Primes

variable {k}

variable (k) in
/-- **The Kummer unit is not an `ℓ`-th power** in `Frac A` unless `ℓ ∣ bᵢ` for all `i`
(the five factors are pairwise non-associate primes of the UFD `k[r,w]`). -/
theorem not_pow_unitProd (ℓ : ℕ) (hℓ : ℓ.Prime) (b : Fin 5 → ℕ) (hb : ¬ ∀ i, ℓ ∣ b i)
    (v : FractionRing (arrangementRing k)) :
    v ^ ℓ ≠ algebraMap (arrangementRing k) (FractionRing (arrangementRing k))
      ((unitProd k b : (arrangementRing k)ˣ) : arrangementRing k) := by
  intro hv
  push Not at hb
  obtain ⟨i, hi⟩ := hb
  have hloc : IsLocalization ((nonZeroDivisors (arrangementRing k)).comap
    (algebraMap (MvPolynomial (Fin 2) k) (arrangementRing k))) (FractionRing (arrangementRing k)) :=
    IsLocalization.localization_localization_isLocalization_of_has_all_units
      (Submonoid.powers (arrangementPoly k)) (nonZeroDivisors (arrangementRing k))
        (FractionRing (arrangementRing k))
      (fun x hx => hx.mem_nonZeroDivisors)
  obtain ⟨⟨a, s, hs⟩, hsa⟩ := IsLocalization.surj
    ((nonZeroDivisors (arrangementRing k)).comap (algebraMap (MvPolynomial (Fin 2) k)
      (arrangementRing k))) v
  simp only at hsa
  have hs0 : s ≠ 0 := by
    rintro rfl
    have : (0 : arrangementRing k) ∈ nonZeroDivisors (arrangementRing k) := by simp at hs
    exact nonZeroDivisors.ne_zero this rfl
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) k)
    (FractionRing (arrangementRing k))) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin 2) k) (arrangementRing k)
      (FractionRing (arrangementRing k))]
    exact (IsFractionRing.injective (arrangementRing k) (FractionRing (arrangementRing k))).comp
      (IsLocalization.injective (arrangementRing k)
      (powers_le_nonZeroDivisors_of_noZeroDivisors (arrangementPoly_ne_zero k)))
  have hfac : ∀ j, algebraMap (arrangementRing k) (FractionRing (arrangementRing k)) (arrFactor k j)
    = algebraMap (MvPolynomial (Fin 2) k) (FractionRing (arrangementRing k)) (piPoly k j) := by
    intro j
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin 2) k) (arrangementRing k)
      (FractionRing (arrangementRing k))]
    congr 1
    fin_cases j <;> simp [arrFactor, arrR, arrW, piPoly]
  have hP : algebraMap (arrangementRing k) (FractionRing (arrangementRing k))
    ((unitProd k b : (arrangementRing k)ˣ) : arrangementRing k) = algebraMap
    (MvPolynomial (Fin 2) k) (FractionRing (arrangementRing k)) (∏ j, piPoly k j ^ b j) := by
    simp only [unitProd, Units.coe_prod, Units.val_pow_eq_pow_val, map_prod, map_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show ((arrUnit k j : (arrangementRing k)ˣ) : arrangementRing k) = arrFactor k j
      from rfl, hfac]
  have heq : a ^ ℓ = s ^ ℓ * ∏ j, piPoly k j ^ b j := by
    apply hinj
    have h1 : algebraMap (MvPolynomial (Fin 2) k) (FractionRing (arrangementRing k)) a = v *
      algebraMap (MvPolynomial (Fin 2) k) (FractionRing (arrangementRing k)) s := by
      exact hsa.symm
    rw [map_pow, h1, map_mul, map_pow, mul_pow, hv, hP]
    ring
  have hQ : ¬ piPoly k i ∣ ∏ j ∈ Finset.univ.erase i, piPoly k j ^ b j := by
    intro hd
    obtain ⟨j, hj, hd⟩ := (prime_piPoly k i).exists_mem_finset_dvd hd
    exact not_dvd_piPoly k (Finset.ne_of_mem_erase hj).symm
      ((prime_piPoly k i).dvd_of_dvd_pow hd)
  refine hi (dvd_of_pow_eq (prime_piPoly k i) hℓ.pos (a := a) hs0 hQ ?_)
  rw [heq, ← Finset.mul_prod_erase Finset.univ (fun j => piPoly k j ^ b j) (Finset.mem_univ i)]
  ring

end DirichletWeylBound.CharSum
