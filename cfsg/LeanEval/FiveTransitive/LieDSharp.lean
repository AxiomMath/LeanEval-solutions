module

public import LeanEval.FiveTransitive.LieDArith

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Siegel

/-- Sharpened class-size arithmetic: with `C = q^(r-2) ≥ q²` the exact count gives
`S ≤ (q²+3) C⁴ = q^(4r-8)(q²+3)`. -/
theorem arith_sharp (q C Z P S : ℕ) (hq : 2 ≤ q) (hC : q ^ 2 ≤ C)
    (hZ : Z * q ≤ q * (q * (q * C) ^ 2 + (q - 1) * (q * C)))
    (hP : P + (Z - 1) * ((q - 1) * (q * C) ^ 2) ≤ (Z - 1) * Z)
    (hS : S * (q * (q ^ 2 - 1)) ≤ P) : S ≤ (q ^ 2 + 3) * C ^ 4 := by
  have hq1 : 1 ≤ q := by omega
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq1
  have hZ' : Z ≤ q * (q * C) ^ 2 + (q - 1) * (q * C) := by
    have : Z * q ≤ (q * (q * C) ^ 2 + (q - 1) * (q * C)) * q := by linarith
    exact Nat.le_of_mul_le_mul_right this (by omega)
  rcases Nat.eq_zero_or_pos Z with hZ0 | hZpos
  · subst hZ0
    simp at hP
    subst hP
    have : S * (q * (q ^ 2 - 1)) ≤ 0 := hS
    have hpos : 0 < q * (q ^ 2 - 1) := Nat.mul_pos (by omega) (by
      have : 4 ≤ q ^ 2 := by nlinarith
      omega)
    have : S = 0 := by
      by_contra hne
      have := Nat.mul_pos (Nat.pos_of_ne_zero hne) hpos
      omega
    simp [this]
  · obtain ⟨u, rfl⟩ : ∃ u, Z = u + 1 := ⟨Z - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hP
    zify [hq1, hq2] at hZ' hP hS ⊢
    have hqz : (2 : ℤ) ≤ q := by exact_mod_cast hq
    have hCz : (q : ℤ) ^ 2 ≤ C := by exact_mod_cast hC
    set D : ℤ := (q : ℤ) * C with hD
    have hCpos : (0 : ℤ) ≤ C := by positivity
    have hDpos : 0 ≤ D := by positivity
    have hu0 : (0 : ℤ) ≤ u := by positivity
    have hZm : (u : ℤ) + 1 ≤ q * D ^ 2 + (q - 1) * D := hZ'
    have hM2 : (0 : ℤ) ≤ D ^ 2 + (q - 1) * D := by
      have : (0 : ℤ) ≤ (q : ℤ) - 1 := by linarith
      positivity
    have hmid : (u : ℤ) + 1 - (q - 1) * D ^ 2 ≤ D ^ 2 + (q - 1) * D := by nlinarith
    have h1 : (P : ℤ) ≤ (q * D ^ 2 + (q - 1) * D) * (D ^ 2 + (q - 1) * D) := by
      have e1 : (P : ℤ) ≤ u * ((u : ℤ) + 1 - (q - 1) * D ^ 2) := by nlinarith
      have e2 : (u : ℤ) * ((u : ℤ) + 1 - (q - 1) * D ^ 2) ≤ u * (D ^ 2 + (q - 1) * D) :=
        mul_le_mul_of_nonneg_left hmid hu0
      have e3 : (u : ℤ) * (D ^ 2 + (q - 1) * D) ≤ (q * D ^ 2 + (q - 1) * D) * (D ^ 2 + (q - 1) * D) :=
        mul_le_mul_of_nonneg_right (by linarith) hM2
      linarith
    have h2 : (q * D ^ 2 + (q - 1) * D) * (D ^ 2 + (q - 1) * D) ≤
        (q : ℤ) * (q ^ 2 - 1) * (q ^ 2 + 3) * C ^ 4 := by
      have key : (q : ℤ) * (q ^ 2 * C + q - 1) * (q * C + q - 1) ≤ (q ^ 2 - 1) * (q ^ 2 + 3) * C ^ 2 := by
        nlinarith [mul_nonneg hCpos (sub_nonneg.mpr hCz), mul_nonneg (sub_nonneg.mpr hCz) (sub_nonneg.mpr hqz),
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hCz) (sub_nonneg.mpr hqz)) (sub_nonneg.mpr hqz)]
      have e : (q * D ^ 2 + (q - 1) * D) * (D ^ 2 + (q - 1) * D) =
          (q : ℤ) * C ^ 2 * ((q : ℤ) * (q ^ 2 * C + q - 1) * (q * C + q - 1)) := by
        rw [hD]; ring
      rw [e]
      calc (q : ℤ) * C ^ 2 * ((q : ℤ) * (q ^ 2 * C + q - 1) * (q * C + q - 1))
          ≤ (q : ℤ) * C ^ 2 * ((q ^ 2 - 1) * (q ^ 2 + 3) * C ^ 2) :=
            mul_le_mul_of_nonneg_left key (by positivity)
        _ = _ := by ring
    have hpos : (0 : ℤ) < q * (q ^ 2 - 1) := by
      have h4 : (4 : ℤ) ≤ q ^ 2 := by nlinarith
      exact mul_pos (by linarith) (by linarith)
    have h3 : (S : ℤ) * (q * (q ^ 2 - 1)) ≤ ((q : ℤ) ^ 2 + 3) * C ^ 4 * (q * (q ^ 2 - 1)) := by
      calc (S : ℤ) * (q * (q ^ 2 - 1)) ≤ P := hS
        _ ≤ _ := h1.trans h2
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 hpos

theorem arith_wrap_sharp (q r Z P S : ℕ) (hq : 2 ≤ q) (hr : 4 ≤ r)
    (hZ : Z * q ≤ q * (q * (q ^ (r - 1)) ^ 2 + (q - 1) * q ^ (r - 1)))
    (hP : P + (Z - 1) * ((q - 1) * q ^ (2 * r - 2)) ≤ (Z - 1) * Z)
    (hS : S * (q * (q ^ 2 - 1)) ≤ P) : S ≤ (q ^ 2 + 3) * q ^ (4 * r - 8) := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
  have e1 : q ^ (t + 2 - 1) = q * q ^ t := by rw [show t + 2 - 1 = t + 1 by omega, pow_succ]; ring
  have e2 : q ^ (2 * (t + 2) - 2) = (q * q ^ t) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_add]; congr 1; omega
  have e3 : q ^ (4 * (t + 2) - 8) = (q ^ t) ^ 4 := by rw [← pow_mul]; congr 1; omega
  have hC : q ^ 2 ≤ q ^ t := Nat.pow_le_pow_right (by omega) (by omega)
  rw [e1] at hZ
  rw [e2] at hP
  rw [e3]
  exact arith_sharp q (q ^ t) Z P S hq hC hZ hP hS

end CFSG.Applications.LeanEval.FiveTransitive.Siegel
