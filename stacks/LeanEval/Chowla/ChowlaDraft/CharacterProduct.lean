module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Characters on a product of rings

Components `mulCharFst`, `mulCharSnd` of a multiplicative character on `R × S`, the product character `mulCharProd`, the equivalence `mulCharProdEquiv`, and the criterion that a product character is principal iff both factors are.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

section Product

variable {R S T : Type*} [CommMonoid R] [CommMonoid S] [CommMonoidWithZero T]

/-- The first factor of a character on a product, restricted along `r ↦ (r,1)`. -/
def mulCharFst (χ : MulChar (R × S) T) : MulChar R T where
  toMonoidHom :=
    { toFun := fun r ↦ χ (r, 1)
      map_one' := χ.map_one
      map_mul' := fun r r' ↦ by simpa using map_mul χ (r, 1) (r', 1) }
  map_nonunit' r hr := χ.map_nonunit (fun h ↦ hr (Prod.isUnit_iff.mp h).1)

/-- The second factor of a character on a product, restricted along `s ↦ (1,s)`. -/
def mulCharSnd (χ : MulChar (R × S) T) : MulChar S T where
  toMonoidHom :=
    { toFun := fun s ↦ χ (1, s)
      map_one' := χ.map_one
      map_mul' := fun s s' ↦ by simpa using map_mul χ (1, s) (1, s') }
  map_nonunit' s hs := χ.map_nonunit (fun h ↦ hs (Prod.isUnit_iff.mp h).2)

/-- A pair of characters defines a character of the product, with zero on every nonunit. -/
def mulCharProd (χ : MulChar R T) (ψ : MulChar S T) : MulChar (R × S) T where
  toMonoidHom :=
    { toFun := fun x ↦ χ x.1 * ψ x.2
      map_one' := by simp
      map_mul' := fun x y ↦ by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; ac_rfl }
  map_nonunit' x hx := by
    by_cases hr : IsUnit x.1
    · have hs : ¬ IsUnit x.2 := fun hs ↦ hx (Prod.isUnit_iff.mpr ⟨hr, hs⟩)
      simp [ψ.map_nonunit hs]
    · simp [χ.map_nonunit hr]

@[simp] theorem mulCharFst_apply (χ : MulChar (R × S) T) (r : R) :
    mulCharFst χ r = χ (r, 1) := rfl

@[simp] theorem mulCharSnd_apply (χ : MulChar (R × S) T) (s : S) :
    mulCharSnd χ s = χ (1, s) := rfl

@[simp] theorem mulCharProd_apply (χ : MulChar R T) (ψ : MulChar S T) (r : R) (s : S) :
    mulCharProd χ ψ (r, s) = χ r * ψ s := rfl

/-- Characters of a product are exactly pairs of characters of the two factors. -/
def mulCharProdEquiv : MulChar (R × S) T ≃* (MulChar R T × MulChar S T) where
  toFun χ := (mulCharFst χ, mulCharSnd χ)
  invFun χ := mulCharProd χ.1 χ.2
  left_inv χ := by
    apply MulChar.ext'
    rintro ⟨r, s⟩
    change χ (r, 1) * χ (1, s) = χ (r, s)
    simpa using (map_mul χ (r, 1) (1, s)).symm
  right_inv χ := by
    apply Prod.ext
    · apply MulChar.ext'
      intro r
      simp
    · apply MulChar.ext'
      intro s
      simp
  map_mul' χ ψ := by
    apply Prod.ext
    · apply MulChar.ext'
      intro r
      simp [MulChar.mul_apply]
    · apply MulChar.ext'
      intro s
      simp [MulChar.mul_apply]

/-- Evaluation factors even on nonunits, with the conventional zero extension. -/
theorem mulChar_apply_prod (χ : MulChar (R × S) T) (r : R) (s : S) :
    χ (r, s) = mulCharFst χ r * mulCharSnd χ s := by
  simpa using map_mul χ (r, 1) (1, s)

/-- A product character is principal precisely when both factor characters are principal. -/
theorem mulChar_eq_one_iff (χ : MulChar (R × S) T) :
    χ = 1 ↔ mulCharFst χ = 1 ∧ mulCharSnd χ = 1 := by
  rw [← (mulCharProdEquiv (R := R) (S := S) (T := T)).map_eq_one_iff]
  change (mulCharFst χ, mulCharSnd χ) = (1, 1) ↔ _
  simp only [Prod.mk.injEq]

/-- If a product character is nonprincipal, at least one factor is nonprincipal. -/
theorem mulChar_ne_one_iff (χ : MulChar (R × S) T) :
    χ ≠ 1 ↔ mulCharFst χ ≠ 1 ∨ mulCharSnd χ ≠ 1 := by
  rw [ne_eq, mulChar_eq_one_iff, not_and_or]

@[simp] theorem mulCharFst_prod (χ : MulChar R T) (ψ : MulChar S T) :
    mulCharFst (mulCharProd χ ψ) = χ := by
  apply MulChar.ext'
  intro r
  simp

@[simp] theorem mulCharSnd_prod (χ : MulChar R T) (ψ : MulChar S T) :
    mulCharSnd (mulCharProd χ ψ) = ψ := by
  apply MulChar.ext'
  intro s
  simp

/-- A constructed product is principal exactly when each input is principal. -/
theorem mulCharProd_eq_one_iff (χ : MulChar R T) (ψ : MulChar S T) :
    mulCharProd χ ψ = 1 ↔ χ = 1 ∧ ψ = 1 := by
  rw [mulChar_eq_one_iff, mulCharFst_prod, mulCharSnd_prod]

end Product

section Quadratic

variable {R S T : Type*} [CommMonoid R] [CommMonoid S] [CommRing T]

/-- Evaluation of a quadratic character is unchanged by any odd power in the domain. -/
theorem quadratic_mulChar_apply_pow_odd {χ : MulChar R T} (hχ : χ.IsQuadratic)
    {p : ℕ} (hp : Odd p) (x : R) : χ (x ^ p) = χ x := by
  have hp0 : p ≠ 0 := by
    obtain ⟨k, hk⟩ := hp
    omega
  calc
    χ (x ^ p) = χ x ^ p := map_pow χ x p
    _ = (χ ^ p) x := (MulChar.pow_apply' χ hp0 x).symm
    _ = χ x := congrArg (fun η : MulChar R T ↦ η x) (hχ.pow_odd hp)

variable [NoZeroDivisors T] [Nontrivial T]

/-- Over a domain, a product character is quadratic iff each factor is quadratic. -/
theorem mulChar_isQuadratic_iff (χ : MulChar (R × S) T) :
    χ.IsQuadratic ↔ (mulCharFst χ).IsQuadratic ∧ (mulCharSnd χ).IsQuadratic := by
  have hf : mulCharFst (χ ^ 2) = (mulCharFst χ) ^ 2 :=
    congrArg Prod.fst (map_pow (mulCharProdEquiv (R := R) (S := S) (T := T)) χ 2)
  have hs : mulCharSnd (χ ^ 2) = (mulCharSnd χ) ^ 2 :=
    congrArg Prod.snd (map_pow (mulCharProdEquiv (R := R) (S := S) (T := T)) χ 2)
  rw [MulChar.isQuadratic_iff_sq_eq_one, mulChar_eq_one_iff, hf, hs,
    MulChar.isQuadratic_iff_sq_eq_one, MulChar.isQuadratic_iff_sq_eq_one]

/-- Quadratic characters on two factors produce a quadratic product character. -/
theorem mulCharProd_isQuadratic_iff (χ : MulChar R T) (ψ : MulChar S T) :
    (mulCharProd χ ψ).IsQuadratic ↔ χ.IsQuadratic ∧ ψ.IsQuadratic := by
  rw [mulChar_isQuadratic_iff, mulCharFst_prod, mulCharSnd_prod]

end Quadratic

end ChowlaAndTwinPrimeOverFqT
