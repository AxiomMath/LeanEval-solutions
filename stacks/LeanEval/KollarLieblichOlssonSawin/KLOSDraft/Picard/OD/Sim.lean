module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Proper
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Calculus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.Basic

set_option maxSynthPendingDepth 3

/-!
# Linear similarity of effective divisors on a proper normal scheme has positive coefficients

`a D₁ ~ b D₂` (`a, b ∈ ℤ ∖ 0`), `D₁, D₂ ≥ 0`, `D₁ ≠ 0` forces `a b > 0`, so after changing
signs we may take `a, b ∈ ℕ_{>0}`.  (The opposite signs would give a nonzero effective principal
divisor.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.ODB

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem linEquiv_nsmul {D D' : Div X} (d : ℕ) (h : LinEquiv X D D') :
    LinEquiv X (d • D) (d • D') := by
  induction d with
  | zero => simpa using LinEquiv.refl (0 : Div X)
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

theorem primeDiv_nonneg' (x : CodimOne X) : 0 ≤ primeDiv x := fun y => by
  by_cases h : y = x
  · subst h; simp [primeDiv]
  · simp [primeDiv, Pi.single_eq_of_ne h]

theorem primeDiv_self (x : CodimOne X) : primeDiv x x = 1 := by simp [primeDiv]

theorem primeDiv_ne_zero (x : CodimOne X) : primeDiv x ≠ 0 := fun h => by
  have := congrFun h x
  rw [primeDiv_self] at this
  simp at this

theorem supp_nsmul_primeDiv (x : CodimOne X) {c : ℕ} (hc : 1 ≤ c) :
    Div.supp (c • primeDiv x) = closure {x.1} := by
  rw [← Lsim.supp_primeDiv]
  unfold Div.supp
  have : Function.support (c • primeDiv x) = Function.support (primeDiv x) := by
    ext z
    simp only [Function.mem_support, Pi.smul_apply, nsmul_eq_mul, ne_eq]
    have : c ≠ 0 := by omega
    show ¬ ((c : ℤ) * primeDiv x z = 0) ↔ _
    simp [mul_eq_zero, this]
  rw [this]

/-- Positivity of linear similarity coefficients. -/
theorem exists_pos_of_linSimilar (hX : IsNormalScheme X) {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) [IsProper f] {D₁ D₂ : Div X} (h₁ : 0 ≤ D₁) (h₂ : 0 ≤ D₂)
    (hne : D₁ ≠ 0) (h : LinSimilar D₁ D₂) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ LinEquiv X (a • D₁) (b • D₂) := by
  -- core: `m₁ > 0` forces `m₂ > 0`
  have core : ∀ m₁ m₂ : ℤ, 0 < m₁ → m₂ ≠ 0 → LinEquiv X (m₁ • D₁) (m₂ • D₂) → 0 < m₂ := by
    intro m₁ m₂ hm₁ hm₂ ⟨g, hg0, hg⟩
    by_contra hneg
    have hneg : m₂ < 0 := by omega
    have hnn : ∀ y : CodimOne X, 0 ≤ X.ord g y.1 := fun y => by
      rw [hg y]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have a1 : 0 ≤ D₁ y := h₁ y
      have a2 : 0 ≤ D₂ y := h₂ y
      nlinarith
    have h0 := ord_eq_zero_of_effective hX f hg0 hnn
    apply hne
    funext y
    have := h0 y
    rw [hg y] at this
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    have a1 : 0 ≤ D₁ y := h₁ y
    have a2 : 0 ≤ D₂ y := h₂ y
    simp only [Pi.zero_apply]
    nlinarith
  have neg : ∀ m₁ m₂ : ℤ, LinEquiv X (m₁ • D₁) (m₂ • D₂) → LinEquiv X ((-m₁) • D₁) ((-m₂) • D₂) :=
    fun m₁ m₂ h => by
      have := Lsim.linEquiv_zsmul h (-1)
      simpa [smul_smul] using this
  obtain ⟨m₁, m₂, hm₁, hm₂, h⟩ := h
  have main : ∀ m₁ m₂ : ℤ, 0 < m₁ → m₂ ≠ 0 → LinEquiv X (m₁ • D₁) (m₂ • D₂) →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ LinEquiv X (a • D₁) (b • D₂) := by
    intro m₁ m₂ h1 h2 h3
    have h4 := core m₁ m₂ h1 h2 h3
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h1.le
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le h4.le
    refine ⟨a, b, by omega, by omega, ?_⟩
    simpa using h3
  rcases lt_or_gt_of_ne hm₁ with hlt | hgt
  · exact main (-m₁) (-m₂) (by omega) (by omega) (neg _ _ h)
  · exact main m₁ m₂ hgt hm₂ h

end KLOS.ODB

end
