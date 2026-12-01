module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

set_option maxSynthPendingDepth 3

@[expose] public section

open Complex

namespace DirichletWeylBound

/-- Multiplication by `p` from residue classes modulo `p` into residue classes modulo `p²`. -/
def principalIncrement (p : ℕ) : ZMod p →+ ZMod (p ^ 2) :=
  ZMod.lift p ⟨(AddMonoidHom.mulLeft (p : ZMod (p ^ 2))).comp
    (Int.castAddHom (ZMod (p ^ 2))), by
      change (p : ZMod (p ^ 2)) * ((p : ℤ) : ZMod (p ^ 2)) = 0
      rw [Int.cast_natCast, ← pow_two, ← Nat.cast_pow, ZMod.natCast_self]⟩

@[simp] lemma principalIncrement_intCast (p : ℕ) (k : ℤ) :
    principalIncrement p (k : ZMod p) = (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
  simp [principalIncrement, ZMod.lift_coe]

@[simp] lemma principalIncrement_mul (p : ℕ) (x y : ZMod p) :
    principalIncrement p x * principalIncrement p y = 0 := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
  rw [principalIncrement_intCast, principalIncrement_intCast]
  calc
    _ = (p : ZMod (p ^ 2)) ^ 2 * (a * b) := by ring
    _ = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- A lift-independent principal unit, with inverse `1 - p*x`. -/
def principalUnit (p : ℕ) (x : ZMod p) : (ZMod (p ^ 2))ˣ where
  val := 1 + principalIncrement p x
  inv := 1 - principalIncrement p x
  val_inv := by
    calc
      _ = 1 - principalIncrement p x * principalIncrement p x := by ring
      _ = 1 := by simp
  inv_val := by
    calc
      _ = 1 - principalIncrement p x * principalIncrement p x := by ring
      _ = 1 := by simp

@[simp] lemma principalUnit_val (p : ℕ) (x : ZMod p) :
    (principalUnit p x : ZMod (p ^ 2)) = 1 + principalIncrement p x := rfl

@[simp] lemma principalUnit_zero (p : ℕ) : principalUnit p 0 = 1 := by
  ext
  simp

lemma principalUnit_add (p : ℕ) (x y : ZMod p) :
    principalUnit p (x + y) = principalUnit p x * principalUnit p y := by
  ext
  simp only [principalUnit_val, Units.val_mul, map_add]
  rw [add_mul, one_mul, mul_add, mul_one, principalIncrement_mul]
  ring

/-- Restrict a character modulo `p²` to the additive group of principal units. -/
noncomputable def principalAddChar {p : ℕ} (χ : DirichletCharacter ℂ (p ^ 2)) : AddChar (ZMod p) ℂ where
  toFun x := χ (principalUnit p x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [principalUnit_add, Units.val_mul, map_mul]

@[simp] lemma principalAddChar_intCast {p : ℕ} (χ : DirichletCharacter ℂ (p ^ 2)) (k : ℤ) :
    principalAddChar χ (k : ZMod p) = χ (1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) := by
  simp [principalAddChar]

/-- Every element in the reduction kernel is a principal unit. -/
lemma exists_principalUnit_of_unitsMap_eq_one {p : ℕ} (u : (ZMod (p ^ 2))ˣ)
    (hu : ZMod.unitsMap (dvd_pow_self p (by decide : 2 ≠ 0)) u = 1) :
    ∃ x : ZMod p, principalUnit p x = u := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (u : ZMod (p ^ 2))
  have hk1 : (k : ZMod p) = 1 := by
    have h := congrArg Units.val hu
    simpa only [ZMod.unitsMap_val, ← hk, ZMod.cast_intCast (dvd_pow_self p (by decide : 2 ≠ 0)),
      Units.val_one] using h
  have hd : (p : ℤ) ∣ k - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 1) p).mp
    simpa using sub_eq_zero.mpr hk1
  obtain ⟨a, ha⟩ := hd
  refine ⟨(a : ZMod p), ?_⟩
  apply Units.ext
  rw [principalUnit_val, principalIncrement_intCast, ← hk]
  have hka : k = 1 + (p : ℤ) * a := by linarith
  rw [hka]
  push_cast
  ring

lemma factorsThrough_of_principalAddChar_eq_one {p : ℕ} [NeZero p]
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : principalAddChar χ = 1) :
    χ.FactorsThrough p := by
  apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap
    (dvd_pow_self p (by decide : 2 ≠ 0))).mpr
  intro u hu
  obtain ⟨x, rfl⟩ := exists_principalUnit_of_unitsMap_eq_one u hu
  apply Units.ext
  have h := DFunLike.congr_fun hχ x
  simpa [principalAddChar, MulChar.coe_toUnitHom] using h

lemma principalAddChar_ne_one_of_isPrimitive {p : ℕ} (hp : p.Prime)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive) :
    principalAddChar χ ≠ 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  intro h
  have hfac := factorsThrough_of_principalAddChar_eq_one χ h
  have hc : χ.conductor ≤ p := Nat.sInf_le hfac
  rw [hχ] at hc
  nlinarith [hp.two_le]

/-- Canonical standard-character coordinates for any additive character on `ZMod p`. -/
lemma exists_stdAddChar_parameter {p : ℕ} [NeZero p] (ψ : AddChar (ZMod p) ℂ) :
    ∃ a : ZMod p, ∀ x : ZMod p, ψ x = ZMod.stdAddChar (a * x) := by
  obtain ⟨a, ha⟩ := AddChar.zmodAddEquiv.surjective ψ
  refine ⟨a, fun x => ?_⟩
  rw [← ha]
  rfl

/-- A primitive character modulo a prime square has a nonzero principal-unit parameter. -/
theorem exists_nonzero_principalUnit_parameter {p : ℕ} [NeZero p] (hp : p.Prime)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive) :
    ∃ a : ZMod p, a ≠ 0 ∧
      ∀ k : ℤ, χ (1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) = ZMod.stdAddChar (a * (k : ZMod p)) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a, ha⟩ := exists_stdAddChar_parameter (principalAddChar χ)
  refine ⟨a, ?_, ?_⟩
  · intro hzero
    apply principalAddChar_ne_one_of_isPrimitive hp χ hχ
    ext x
    simp [ha, hzero]
  · intro k
    simpa using ha (k : ZMod p)

end DirichletWeylBound
