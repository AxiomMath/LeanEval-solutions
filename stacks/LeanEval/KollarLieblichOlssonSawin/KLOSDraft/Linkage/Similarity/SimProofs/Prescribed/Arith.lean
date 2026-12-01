module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Ample

set_option maxSynthPendingDepth 3

/-!
# Divisor arithmetic for `exists_common_bundle`

* `exists_pos_linEquiv`: linearly similar prime divisors satisfy `a H₁ ~ b H₂` with `a, b ≥ 1`
  (an effective nonzero principal divisor cannot exist when the constants are `κ`).
* `supp_nsmul_primeDiv`: `Supp (c • [x]) = closure {x}` for `c ≥ 1`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Classical

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem primeDiv_apply (x y : CodimOne X) : primeDiv x y = if y = x then 1 else 0 := by
  classical
  by_cases h : y = x
  · subst h; simp [primeDiv]
  · simp [primeDiv, Pi.single_eq_of_ne h, h]

theorem supp_nsmul_primeDiv (x : CodimOne X) {c : ℕ} (hc : 1 ≤ c) :
    Div.supp (c • primeDiv x) = closure {x.1} := by
  have : Function.support (c • primeDiv x) = {x} := by
    ext y
    rw [Function.mem_support, Set.mem_singleton_iff, Pi.smul_apply, primeDiv_apply]
    split_ifs with h
    · simp [h]; omega
    · simp [h]
  unfold Div.supp
  rw [this]
  simp

section
variable {κ : Type u} [Field κ] [Algebra κ X.functionField]

/-- A rational function without poles on a scheme with constant field `κ` has no zeros. -/
theorem ord_eq_zero_of_effective (hκ : IsConstantField X κ) {g : X.functionField} (hg0 : g ≠ 0)
    (heff : ∀ y : CodimOne X, 0 ≤ X.ord g y.1) (y : X) : X.ord g y = 0 := by
  obtain ⟨c, hc⟩ := (hκ g).1 (Or.inl fun y => heff y)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hg0 (by simpa using hc.symm)
  rw [← hc]
  exact ord_algebraMap_eq_zero κ hκ hc0 y

theorem not_isPrincipal_mixed (hκ : IsConstantField X κ) (x₁ x₂ : CodimOne X) {p q : ℤ}
    (hp : 0 < p) (hq : q < 0) : ¬ IsPrincipal X (p • primeDiv x₁ - q • primeDiv x₂) := by
  rintro ⟨g, hg0, hg⟩
  have hval : ∀ y : CodimOne X, X.ord g y.1 =
      p * (if y = x₁ then 1 else 0) - q * (if y = x₂ then 1 else 0) := by
    intro y
    rw [hg y]
    simp [primeDiv_apply]
  have heff : ∀ y : CodimOne X, 0 ≤ X.ord g y.1 := by
    intro y
    rw [hval y]
    split_ifs <;> omega
  have h0 := ord_eq_zero_of_effective hκ hg0 heff x₁.1
  have h1 := hval x₁
  rw [h0] at h1
  by_cases e : x₁ = x₂ <;> simp [e] at h1 <;> omega

theorem exists_pos_linEquiv (hκ : IsConstantField X κ) (x₁ x₂ : CodimOne X)
    (h : LinSimilar (primeDiv x₁) (primeDiv x₂)) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ LinEquiv X (a • primeDiv x₁) (b • primeDiv x₂) := by
  have pos : ∀ p q : ℤ, 0 < p → 0 < q → IsPrincipal X (p • primeDiv x₁ - q • primeDiv x₂) →
      ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ LinEquiv X (a • primeDiv x₁) (b • primeDiv x₂) := by
    intro p q hp hq hpr
    refine ⟨p.toNat, q.toNat, by omega, by omega, ?_⟩
    have e1 : (p.toNat • primeDiv x₁ : Div X) = p • primeDiv x₁ := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg hp.le]
    have e2 : (q.toNat • primeDiv x₂ : Div X) = q • primeDiv x₂ := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg hq.le]
    unfold LinEquiv
    rw [e1, e2]
    exact hpr
  have negeq : ∀ p q : ℤ, -(p • primeDiv x₁ - q • primeDiv x₂) =
      (-p) • primeDiv x₁ - (-q) • primeDiv x₂ := by
    intro p q
    rw [neg_smul, neg_smul]
    abel
  obtain ⟨m₁, m₂, h₁, h₂, hl⟩ := h
  unfold LinEquiv at hl
  rcases lt_or_gt_of_ne h₁ with h₁' | h₁' <;> rcases lt_or_gt_of_ne h₂ with h₂' | h₂'
  · exact pos (-m₁) (-m₂) (by omega) (by omega) (by rw [← negeq]; exact hl.neg)
  · exact absurd (by rw [← negeq]; exact hl.neg)
      (not_isPrincipal_mixed hκ x₁ x₂ (p := -m₁) (q := -m₂) (by omega) (by omega))
  · exact absurd hl (not_isPrincipal_mixed hκ x₁ x₂ h₁' h₂')
  · exact pos m₁ m₂ h₁' h₂' hl
end

end KLOS.Lsim

end
