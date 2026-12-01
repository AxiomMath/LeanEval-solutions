module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Canonical extensions splitting a polynomial

Chooses a canonical progression of finite extensions of `F` (via `canonicalExtensionStep`) whose degrees are even, divisible by a prescribed `m`, and large enough to split a given polynomial `C`; records their cardinalities and the divisibility `m ∣ |E| - 1`.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
noncomputable section
variable (F : Type*) [Field F] [Finite F]
variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The actual chosen extension splits C whenever its degree is divisible by the splitting-field degree. -/
theorem splits_canonicalExtension_of_splittingField_finrank_dvd (C : F[X]) (r : ℕ) [NeZero r]
    (hr : Module.finrank F C.SplittingField ∣ r) :
    (C.map (algebraMap F (FiniteField.Extension F p r))).Splits := by
  obtain ⟨f⟩ : Nonempty (C.SplittingField →ₐ[F] FiniteField.Extension F p r) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by rwa [FiniteField.finrank_extension])
  have hs := (SplittingField.splits C).map f.toRingHom
  rw [Polynomial.map_map] at hs
  convert hs using 1
  congr 1
  exact f.comp_algebraMap.symm

/-- A fixed even progression accommodates both the actual splitting field and Euler's exponent. -/
def canonicalExtensionStep (C : F[X]) (m : ℕ) : ℕ :=
  2*Module.finrank F C.SplittingField*Nat.totient m

omit [Finite F] in
/-- The canonical extension step is positive. -/
theorem canonicalExtensionStep_pos (C : F[X]) {m : ℕ} (hm : 0< m) :
    0< canonicalExtensionStep F C m :=
  Nat.mul_pos (Nat.mul_pos (by decide) Module.finrank_pos) (Nat.totient_pos.mpr hm)

/-- The canonical extension step is nonzero, as an instance. -/
instance canonicalExtensionStep_neZero (C : F[X]) (m : ℕ) [NeZero m] :
    NeZero (canonicalExtensionStep F C m) :=
  NeZero.of_pos (canonicalExtensionStep_pos F C (NeZero.pos m))

omit [Finite F] in
/-- The canonical extension step is even. -/
theorem canonicalExtensionStep_even (C : F[X]) (m : ℕ) : Even (canonicalExtensionStep F C m) := by
  exact ⟨Module.finrank F C.SplittingField*Nat.totient m,by unfold canonicalExtensionStep; ring⟩

/-- Every positive member of the fixed progression splits the actual polynomial. -/
theorem splits_canonicalExtension_progression (C : F[X]) (m n : ℕ) [NeZero m] [NeZero n] :
    (C.map (algebraMap F (FiniteField.Extension F p (canonicalExtensionStep F C m*n)))).Splits := by
  apply splits_canonicalExtension_of_splittingField_finrank_dvd F p
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

/-- Exact cardinality of every actual field on the fixed progression. -/
theorem card_canonicalExtension_progression (C : F[X]) (m n : ℕ) [NeZero m] [NeZero n] :
    Nat.card (FiniteField.Extension F p (canonicalExtensionStep F C m*n)) =
      (Nat.card F)^(canonicalExtensionStep F C m*n) :=
  FiniteField.natCard_extension F p _

/-- Every progression field contains the full cyclic order m in its multiplicative group. -/
theorem dvd_card_sub_one_canonicalExtension_progression (C : F[X]) (m n : ℕ)
    [NeZero m] [NeZero n] (hm : Nat.Coprime (Nat.card F) m) :
    m ∣ Nat.card (FiniteField.Extension F p (canonicalExtensionStep F C m*n))-1 := by
  rw [card_canonicalExtension_progression]
  have he := (Nat.ModEq.pow_totient hm).pow (2*Module.finrank F C.SplittingField*n)
  have he' : (Nat.card F)^(canonicalExtensionStep F C m*n) ≡ 1 [MOD m] := by
    simpa only [one_pow,←pow_mul,canonicalExtensionStep,mul_assoc,mul_comm,mul_left_comm] using he
  exact he'.symm.dvd'

/-- The actual progression fields have square cardinality with an explicit square root. -/
theorem card_canonicalExtension_progression_square (C : F[X]) (m n : ℕ) [NeZero m] [NeZero n] :
    Nat.card (FiniteField.Extension F p (canonicalExtensionStep F C m*n)) =
      ((Nat.card F)^(Module.finrank F C.SplittingField*Nat.totient m*n))^2 := by
  rw [card_canonicalExtension_progression,←pow_mul]
  congr 1
  unfold canonicalExtensionStep
  ring

/-- A positive even fixed progression simultaneously splits C and admits all mth roots of unity. -/
theorem canonicalExtension_splitting_and_card (C : F[X]) (m n : ℕ) [NeZero m] [NeZero n]
    (hm : Nat.Coprime (Nat.card F) m) :
    (C.map (algebraMap F (FiniteField.Extension F p (canonicalExtensionStep F C m*n)))).Splits ∧
    m ∣ Nat.card (FiniteField.Extension F p (canonicalExtensionStep F C m*n))-1 ∧
    Nat.card (FiniteField.Extension F p (canonicalExtensionStep F C m*n)) =
      ((Nat.card F)^(Module.finrank F C.SplittingField*Nat.totient m*n))^2 :=
  ⟨splits_canonicalExtension_progression F p C m n,
    dvd_card_sub_one_canonicalExtension_progression F p C m n hm,
    card_canonicalExtension_progression_square F p C m n⟩

omit [Finite F] in
/-- The order-one case gives a positive even splitting progression with no totient enlargement. -/
theorem canonicalExtensionStep_one (C : F[X]) :
    canonicalExtensionStep F C 1=2*Module.finrank F C.SplittingField := by
  simp [canonicalExtensionStep]

/-- A fixed positive even step works for every positive index, including unit or zero C and m=1. -/
theorem exists_canonicalExtension_progression (C : F[X]) (m : ℕ) (hm : 0< m)
    (hcop : Nat.Coprime (Nat.card F) m) :
    ∃ (s : ℕ) (hs : 0< s), Even s ∧ ∀ (n : ℕ) (hn : 0< n),
      letI : NeZero (s*n) := NeZero.of_pos (Nat.mul_pos hs hn)
      (C.map (algebraMap F (FiniteField.Extension F p (s*n)))).Splits ∧
      m ∣ Nat.card (FiniteField.Extension F p (s*n))-1 ∧
      Nat.card (FiniteField.Extension F p (s*n))=(Nat.card F)^(s*n) := by
  let : NeZero m := NeZero.of_pos hm
  refine ⟨canonicalExtensionStep F C m,canonicalExtensionStep_pos F C hm,
    canonicalExtensionStep_even F C m,?_⟩
  intro n hn
  let : NeZero n := NeZero.of_pos hn
  exact ⟨splits_canonicalExtension_progression F p C m n,
    dvd_card_sub_one_canonicalExtension_progression F p C m n hcop,
    card_canonicalExtension_progression F p C m n⟩

end
end ChowlaAndTwinPrimeOverFqT
