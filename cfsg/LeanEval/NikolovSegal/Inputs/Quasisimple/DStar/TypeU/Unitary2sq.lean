module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Unitary "sum of two squares" (node `qs-dstar-typeU-witness`)

`F` of order `q²`, `σ x = x^q`.  Given `ζ` with `ζ^{q+1} = 1` (and `q` odd) there are `a, b` with
`σ a · a + σ b · b = 1`, `σ a · b = σ b · a`, `a² + b² = ζ`.
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeU

variable {F : Type*} [Field F]

/-- Hilbert 90 for the order-two Frobenius. -/
theorem exists_hilbert90 [Finite F] {q : ℕ} (hcard : Nat.card F = q ^ 2) (hq : 2 ≤ q)
    (σ : F ≃+* F) (hσ : ∀ x, σ x = x ^ q) (ζ : F) (hζ : ζ ^ (q + 1) = 1) :
    ∃ u : F, u ≠ 0 ∧ u = ζ * σ u := by
  classical
  haveI := Fintype.ofFinite F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at hζ; exact zero_ne_one hζ
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 ζ hζ0))
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hcard]
  have h1 : g ^ (m * (q + 1)) = 1 := by
    have : ((Units.mk0 ζ hζ0) ^ (q + 1) : Fˣ) = 1 := Units.ext (by simpa using hζ)
    rw [← hm, ← zpow_natCast, ← zpow_mul] at this
    simpa using this
  have h2 : ((q ^ 2 - 1 : ℕ) : ℤ) ∣ m * (q + 1) := by
    rw [← hord]; exact orderOf_dvd_iff_zpow_eq_one.2 h1
  have hq1 : (q : ℤ) - 1 ∣ m := by
    have : ((q ^ 2 - 1 : ℕ) : ℤ) = ((q : ℤ) - 1) * (q + 1) := by
      have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
      push_cast [Nat.cast_sub this]; ring
    rw [this] at h2
    exact (mul_dvd_mul_iff_right (by omega : ((q : ℤ) + 1) ≠ 0)).1 h2
  obtain ⟨j, hj⟩ := hq1
  refine ⟨((g ^ (-j) : Fˣ) : F), (g ^ (-j)).ne_zero, ?_⟩
  rw [hσ, ← Units.val_pow_eq_pow_val]
  have : (Units.mk0 ζ hζ0 : Fˣ) = g ^ m := hm.symm
  have hz : ζ = ((g ^ m : Fˣ) : F) := by rw [← this]; rfl
  rw [hz, ← Units.val_mul, Units.val_inj, hj, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  ring

theorem exists_ab [Finite F] {q : ℕ} (hcard : Nat.card F = q ^ 2) (hq : 2 ≤ q) (hodd : Odd q)
    (σ : F ≃+* F) (hσ : ∀ x, σ x = x ^ q) (ζ : F) (hζ : ζ ^ (q + 1) = 1) :
    ∃ a b : F, σ a * a + σ b * b = 1 ∧ σ a * b - σ b * a = 0 ∧ a ^ 2 + b ^ 2 = ζ := by
  classical
  haveI := Fintype.ofFinite F
  have hinv : ∀ x, σ (σ x) = x := fun x => by
    rw [hσ, hσ, ← pow_mul, ← sq, ← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hc : ringChar F = 2 :=
      CharP.ringChar_of_prime_eq_zero Nat.prime_two (by exact_mod_cast h)
    have := FiniteField.even_card_of_char_two hc
    rw [Fintype.card_eq_nat_card, hcard] at this
    obtain ⟨k, hk⟩ := hodd
    subst hk
    have h3 : (2 * k + 1) ^ 2 = 2 * (2 * k * k + 2 * k) + 1 := by ring
    rw [h3] at this
    omega
  have hζσ : σ ζ * ζ = 1 := by rw [hσ, ← pow_succ]; exact hζ
  have hmod : Fintype.card F % 4 ≠ 3 := by
    rw [Fintype.card_eq_nat_card, hcard]
    obtain ⟨k, hk⟩ := hodd
    subst hk
    have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    omega
  obtain ⟨i, hi⟩ := FiniteField.isSquare_neg_one_iff.2 hmod
  have hi2 : i ^ 2 = -1 := by rw [sq]; exact hi.symm
  have hi0 : i ≠ 0 := by intro h; rw [h] at hi2; simp at hi2
  have hσi : σ i = i ∨ σ i = -i := by
    have : (σ i - i) * (σ i + i) = 0 := by
      have : σ i ^ 2 = -1 := by rw [← map_pow, hi2, map_neg, map_one]
      linear_combination this - hi2
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases hσi with hσi | hσi
  · -- σ i = i
    obtain ⟨u, hu0, hu⟩ := exists_hilbert90 hcard hq σ hσ ζ hζ
    have hw0 : σ u ≠ 0 := by simpa using hu0
    set w := σ u with hwdef
    have hσu : σ w = u := hinv u
    have hu' : u = ζ * w := hu
    have hσ2 : σ 2 = 2 := map_ofNat σ 2
    have ea : σ ((u + w⁻¹) / 2) = (w + u⁻¹) / 2 := by
      rw [map_div₀, map_add, map_inv₀, hσu, hσ2]
    have eb : σ ((u - w⁻¹) / (2 * i)) = (w - u⁻¹) / (2 * i) := by
      rw [map_div₀, map_sub, map_inv₀, hσu, map_mul, hσ2, hσi]
    refine ⟨(u + w⁻¹) / 2, (u - w⁻¹) / (2 * i), ?_, ?_, ?_⟩
    · rw [ea, eb]
      field_simp
      try simp only [hi2]
      ring
    · rw [ea, eb]
      field_simp
      try simp only [hi2]
      ring
    · field_simp
      try simp only [hi2]
      rw [hu']
      ring
  · -- σ i = -i
    have hζ0 : ζ ≠ 0 := by
      intro h; rw [h] at hζσ; simp at hζσ
    have hσζ : σ ζ = ζ⁻¹ := by
      exact eq_inv_of_mul_eq_one_left hζσ
    have hσ2 : σ 2 = 2 := map_ofNat σ 2
    have ea : σ ((1 + ζ) / 2) = (1 + ζ⁻¹) / 2 := by
      rw [map_div₀, map_add, map_one, hσζ, hσ2]
    have eb : σ ((1 - ζ) / (2 * i)) = (1 - ζ⁻¹) / (2 * -i) := by
      rw [map_div₀, map_sub, map_one, hσζ, map_mul, hσ2, hσi]
    refine ⟨(1 + ζ) / 2, (1 - ζ) / (2 * i), ?_, ?_, ?_⟩
    · rw [ea, eb]
      field_simp
      try simp only [hi2]
      ring
    · rw [ea, eb]
      field_simp
      try simp only [hi2]
      ring
    · field_simp
      try simp only [hi2]
      ring

end NikolovSegal.Quasisimple.DStar.TypeU
