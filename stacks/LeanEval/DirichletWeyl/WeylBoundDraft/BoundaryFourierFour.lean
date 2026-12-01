module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourierRows
public import LeanEval.DirichletWeyl.WeylBoundDraft.UnitBoundaryClassification

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryFourierFour

open Complex

/-- Every unit modulo four has square one. -/
theorem unit_square (a : ZMod 4) (ha : IsUnit a) : a^2 = 1 := by
  have h : ∀ a : ZMod 4, IsUnit a → a^2 = 1 := by decide +kernel
  exact h a ha

/-- Units fix the nonzero nonunit first-coordinate stratum modulo four. -/
theorem unit_mul_two (a : ZMod 4) (ha : IsUnit a) : a*2 = 2 := by
  have h : ∀ a : ZMod 4, IsUnit a → a*2 = 2 := by decide +kernel
  exact h a ha

/-- The two nonunit strata modulo four are zero and two. -/
theorem nonunit_cases (a : ZMod 4) (ha : ¬IsUnit a) : a = 0 ∨ a = 2 := by
  have h : ∀ a : ZMod 4, ¬IsUnit a → a = 0 ∨ a = 2 := by decide +kernel
  exact h a ha

/-- Squared inverse characters modulo four are the principal character, including at nonunits. -/
theorem inverse_square (χ : DirichletCharacter ℂ 4) : (χ⁻¹)^2 = 1 := by
  ext u
  rw [MulChar.pow_apply_coe, ← map_pow, unit_square _ u.isUnit, map_one, MulChar.one_apply_coe]

/-- Unit first-coordinate rows are constant under the genuine unipotent and diagonal laws. -/
theorem unit_row (K : ZMod 4 → ZMod 4 → ℂ)
    (hU : ∀ c d b, K c (c*b+d) = K c d)
    (hD : ∀ (u : (ZMod 4)ˣ) c d, K ((u⁻¹ : (ZMod 4)ˣ)*c) ((u : ZMod 4)*d) = K c d)
    (c d : ZMod 4) (hc : IsUnit c) : K c d = K 1 0 := by
  obtain ⟨u, rfl⟩ := hc
  have hd : ∀ (v : (ZMod 4)ˣ) c d,
      K ((v⁻¹ : (ZMod 4)ˣ)*c) ((v : ZMod 4)*d) = K c d * (1 : DirichletCharacter ℂ 4) v := by
    intro v c d
    simpa using hD v c d
  simpa using UnitBoundaryClassification.first_unit K 1 hU hd u d

/-- The zero row is supported on units, with its own actual constant. -/
theorem zero_row (K : ZMod 4 → ZMod 4 → ℂ)
    (hD : ∀ (u : (ZMod 4)ˣ) c d, K ((u⁻¹ : (ZMod 4)ˣ)*c) ((u : ZMod 4)*d) = K c d)
    (hS : ∀ c d, ¬IsUnit c → ¬IsUnit d → K c d = 0) (d : ZMod 4) :
    K 0 d = if IsUnit d then K 0 1 else 0 := by
  by_cases hd : IsUnit d
  · rw [ite_eq_left hd]
    obtain ⟨u, rfl⟩ := hd
    simpa using hD u 0 1
  · rw [ite_eq_right hd]
    exact hS 0 d (by decide +kernel) hd

/-- The middle row retains its independent oldform constant. -/
theorem middle_row (K : ZMod 4 → ZMod 4 → ℂ)
    (hD : ∀ (u : (ZMod 4)ˣ) c d, K ((u⁻¹ : (ZMod 4)ˣ)*c) ((u : ZMod 4)*d) = K c d)
    (hS : ∀ c d, ¬IsUnit c → ¬IsUnit d → K c d = 0) (d : ZMod 4) :
    K 2 d = if IsUnit d then K 2 1 else 0 := by
  by_cases hd : IsUnit d
  · rw [ite_eq_left hd]
    obtain ⟨u, rfl⟩ := hd
    simpa only [unit_mul_two _ (u⁻¹).isUnit, mul_one] using hD u 2 1
  · rw [ite_eq_right hd]
    exact hS 2 d (by decide +kernel) hd

/-- Primitive-row support gives all three genuine boundary strata at modulus four. -/
theorem classification (K : ZMod 4 → ZMod 4 → ℂ)
    (hU : ∀ c d b, K c (c*b+d) = K c d)
    (hD : ∀ (u : (ZMod 4)ˣ) c d, K ((u⁻¹ : (ZMod 4)ˣ)*c) ((u : ZMod 4)*d) = K c d)
    (hS : ∀ c d, ¬IsUnit c → ¬IsUnit d → K c d = 0) (c d : ZMod 4) :
    K c d = if IsUnit c then K 1 0
      else if IsUnit d then (if c = 0 then K 0 1 else K 2 1) else 0 := by
  by_cases hc : IsUnit c
  · rw [ite_eq_left hc, unit_row K hU hD c d hc]
  · rw [ite_eq_right hc]
    rcases nonunit_cases c hc with rfl | rfl
    · simpa using zero_row K hD hS d
    · simpa only [ite_eq_right (show (2 : ZMod 4) ≠ 0 by decide +kernel)] using
        middle_row K hD hS d

/-- The complete local transform includes both separate Ramanujan rows. -/
theorem fourier (K : ZMod 4 → ZMod 4 → ℂ)
    (hU : ∀ c d b, K c (c*b+d) = K c d)
    (hD : ∀ (u : (ZMod 4)ˣ) c d, K ((u⁻¹ : (ZMod 4)ˣ)*c) ((u : ZMod 4)*d) = K c d)
    (hS : ∀ c d, ¬IsUnit c → ¬IsUnit d → K c d = 0) (c k : ZMod 4) :
    BoundaryPartialFourier.value 4 K c k =
      if IsUnit c then (if k = 0 then K 1 0 else 0)
      else BoundaryFourierSums.ramanujan k * (if c = 0 then K 0 1 else K 2 1) / 4 := by
  by_cases hc : IsUnit c
  · rw [ite_eq_left hc]
    exact BoundaryFourierRows.constant_row K c (K 1 0) (fun d => unit_row K hU hD c d hc) k
  · rw [ite_eq_right hc]
    exact BoundaryFourierRows.units_row K c _
      (fun d => by rw [classification K hU hD hS c d, ite_eq_right hc]) k

end DirichletWeylBound.BoundaryFourierFour
