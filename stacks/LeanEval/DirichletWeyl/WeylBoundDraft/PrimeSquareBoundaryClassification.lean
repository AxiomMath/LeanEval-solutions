module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UnitBoundaryClassification
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumIntermediate
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumTrivial
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeSquareSum

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.PrimeSquareBoundaryClassification

open Complex PrimeSquare

variable {p : ℕ} [Fact p.Prime]

/-- Every nonzero nonunit at prime-square level is a nonzero principal increment. -/
theorem nonunit_increment (c : ZMod (p^2)) (hc : ¬ IsUnit c) (hc0 : c ≠ 0) :
    ∃ x : ZMod p, x ≠ 0 ∧ c = principalIncrement p x := by
  have hr : reduction p c = 0 := by
    by_contra hn
    exact hc ((CompleteCharacterSumTrivial.primePower_isUnit_iff
      (Fact.out : p.Prime) (by decide : 0 < 2) c).mpr hn)
  obtain ⟨x, hx⟩ := CompleteCharacterSumIntermediate.exists_increment c hr
  refine ⟨x, ?_, hx⟩
  intro h
  apply hc0
  simpa only [h, map_zero] using hx

/-- Vanishing of the middle stratum and genuine primitive-row support give the two end strata. -/
theorem value (K : ZMod (p^2) → ZMod (p^2) → ℂ) (κ : DirichletCharacter ℂ (p^2))
    (hU : ∀ (c d b : ZMod (p^2)), K c (c * b + d) = K c d)
    (hD : ∀ (u : (ZMod (p^2))ˣ) (c d : ZMod (p^2)),
      K (((u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2)) * c) ((u : ZMod (p^2)) * d) = K c d * κ (u : ZMod (p^2)))
    (hS : ∀ c d, ¬ IsUnit c → ¬ IsUnit d → K c d = 0)
    (hM : ∀ x : ZMod p, x ≠ 0 → K (principalIncrement p x) 1 = 0)
    (c d : ZMod (p^2)) :
    K c d = if c = 0 then κ d * K 0 1 else κ⁻¹ c * K 1 0 := by
  classical
  let : Fact (1 < p^2) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide : (2:ℕ) ≠ 0)⟩
  by_cases hc0 : c = 0
  · rw [ite_eq_left hc0, hc0]
    by_cases hd : IsUnit d
    · obtain ⟨u, rfl⟩ := hd
      simpa only [mul_zero] using UnitBoundaryClassification.second_unit K κ hD 0 u
    · rw [hS 0 d not_isUnit_zero hd, κ.map_nonunit hd, zero_mul]
  · rw [ite_eq_right hc0]
    by_cases hc : IsUnit c
    · obtain ⟨u, rfl⟩ := hc
      exact UnitBoundaryClassification.first_unit K κ hU hD u d
    · rw [(κ⁻¹).map_nonunit hc, zero_mul]
      by_cases hd : IsUnit d
      · obtain ⟨u, rfl⟩ := hd
        rw [UnitBoundaryClassification.second_unit K κ hD]
        have hu : ¬ IsUnit ((u : ZMod (p^2)) * c) := by
          intro h
          exact hc (isUnit_of_mul_isUnit_right h)
        have hu0 : (u : ZMod (p^2)) * c ≠ 0 := by
          intro h
          apply hc0
          have hh := congrArg (fun z : ZMod (p^2) => (↑u⁻¹ : ZMod (p^2)) * z) h
          simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using hh
        obtain ⟨x, hx, he⟩ := nonunit_increment _ hu hu0
        rw [he, hM x hx, mul_zero]
      · exact hS c d hc hd

end DirichletWeylBound.PrimeSquareBoundaryClassification
