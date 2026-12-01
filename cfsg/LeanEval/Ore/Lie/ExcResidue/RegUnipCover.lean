module

public import LeanEval.Ore.Lie.ExcSmall.LeviTransport
public import LeanEval.Ore.Lie.PSL.Cyclic
public import Mathlib.GroupTheory.OrderOfElement
public import LeanEval.Ore.Lie.ExcSmall.LevSL

/-!
# Regular unipotents of `SL_n(K)`: conjugacy and the cover datum (exceptional residue, q = 4)

If `gcd(n, |K| - 1) = 1` then any two regular unipotents of `SL_n(K)` are `SL_n(K)`-conjugate, the
centre is trivial, and every `A ∈ SL_n(K)` is `P S P⁻¹ · Q S^ε Q⁻¹` for a fixed regular unipotent `S`
(Lev's `regunip_factor_ge4`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open Matrix CFSG.LeanEval.Ore CFSG.LeanEval.Ore.ExcSmall

variable {n : ℕ} {K : Type} [Field K] [Finite K]

/-- `x ↦ x^n` is surjective on `Kˣ` when `gcd (n, |K|-1) = 1`. -/
theorem exists_unit_pow_eq (hc : Nat.Coprime n (Nat.card K - 1)) (d : Kˣ) :
    ∃ r : Kˣ, r ^ n = d := by
  haveI : Fintype K := Fintype.ofFinite K
  have h : (Nat.card Kˣ).Coprime n := by
    rw [Nat.card_units]; exact hc.symm
  exact ⟨(powCoprime h).symm d, by simpa using (powCoprime h).apply_symm_apply d⟩

theorem unit_pow_eq_one (hc : Nat.Coprime n (Nat.card K - 1)) {r : Kˣ} (hr : r ^ n = 1) : r = 1 := by
  haveI : Fintype K := Fintype.ofFinite K
  have h : (Nat.card Kˣ).Coprime n := by
    rw [Nat.card_units]; exact hc.symm
  have := (powCoprime h).injective (a₁ := r) (a₂ := 1) (by simpa using hr)
  exact this

theorem sl_center_eq_one (hn : 1 ≤ n) (hc : Nat.Coprime n (Nat.card K - 1))
    {A : Matrix.SpecialLinearGroup (Fin n) K}
    (hA : A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)) : A = 1 := by
  obtain ⟨r, hr, hAr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  rw [Fintype.card_fin] at hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hr
    exact zero_ne_one hr
  have h1 : Units.mk0 r hr0 = 1 := unit_pow_eq_one hc (Units.ext (by simpa using hr))
  have : r = 1 := by simpa using congrArg Units.val h1
  apply Subtype.ext
  rw [← hAr, this]
  simp

theorem regUnip_conj_SL (hn : 1 ≤ n) (hc : Nat.Coprime n (Nat.card K - 1))
    {A B : Matrix.SpecialLinearGroup (Fin n) K}
    (hA : IsRegUnip (A : Matrix (Fin n) (Fin n) K)) (hB : IsRegUnip (B : Matrix (Fin n) (Fin n) K)) :
    ∃ P : Matrix.SpecialLinearGroup (Fin n) K, P * A * P⁻¹ = B := by
  obtain ⟨T, hT, hTAB⟩ := regUnip_conj hA hB
  obtain ⟨d, hd⟩ := (Matrix.isUnit_iff_isUnit_det T).1 hT
  obtain ⟨r, hr⟩ := exists_unit_pow_eq hc d
  let P : Matrix.SpecialLinearGroup (Fin n) K :=
    ⟨((r⁻¹ : Kˣ) : K) • T, by
      rw [Matrix.det_smul, Fintype.card_fin, ← hd]
      rw [← Units.val_pow_eq_pow_val, ← hr]
      simp⟩
  refine ⟨P, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  show (((r⁻¹ : Kˣ) : K) • T) * (A : Matrix (Fin n) (Fin n) K) =
    (B : Matrix (Fin n) (Fin n) K) * (((r⁻¹ : Kˣ) : K) • T)
  rw [Matrix.mul_smul, Matrix.smul_mul, hTAB]

theorem isRegUnip_inv_SL {S : Matrix.SpecialLinearGroup (Fin n) K}
    (h : IsRegUnip (S : Matrix (Fin n) (Fin n) K)) :
    IsRegUnip ((S⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  refine IsRegUnip.inv_of_mul h ?_ ?_
  · have := congrArg (fun x : Matrix.SpecialLinearGroup (Fin n) K => (x : Matrix (Fin n) (Fin n) K))
      (inv_mul_cancel S)
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at this
    exact this
  · have := congrArg (fun x : Matrix.SpecialLinearGroup (Fin n) K => (x : Matrix (Fin n) (Fin n) K))
      (mul_inv_cancel S)
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at this
    exact this

theorem isRegUnip_zpow_SL {S : Matrix.SpecialLinearGroup (Fin n) K}
    (h : IsRegUnip (S : Matrix (Fin n) (Fin n) K)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsRegUnip ((S ^ ε : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  rcases hε with rfl | rfl
  · simpa using h
  · simpa using isRegUnip_inv_SL h

theorem isRegUnip_SL_of_matrix {B : Matrix (Fin n) (Fin n) K} (hB : IsRegUnip B) :
    ∃ B' : Matrix.SpecialLinearGroup (Fin n) K, (B' : Matrix (Fin n) (Fin n) K) = B :=
  ⟨⟨B, IsRegUnip.det_eq_one hB⟩, rfl⟩

/-- **Cover datum.** -/
theorem regUnip_cover (hn : 2 ≤ n) (h4 : 4 ≤ Nat.card K) (hc : Nat.Coprime n (Nat.card K - 1))
    {S : Matrix.SpecialLinearGroup (Fin n) K} (hS : IsRegUnip (S : Matrix (Fin n) (Fin n) K))
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (A : Matrix.SpecialLinearGroup (Fin n) K) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin n) K, A = P * S * P⁻¹ * (Q * S ^ ε * Q⁻¹) := by
  by_cases hA : A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)
  · have h1 := sl_center_eq_one (by omega) hc hA
    subst h1
    rcases hε with rfl | rfl
    · obtain ⟨Q, hQ⟩ := regUnip_conj_SL (by omega) hc hS (isRegUnip_inv_SL hS)
      exact ⟨1, Q, by rw [zpow_one, hQ]; simp⟩
    · exact ⟨1, 1, by simp⟩
  · obtain ⟨B, C, hB, hC, hBC⟩ := regunip_factor_ge4 n hn K h4 A hA
    obtain ⟨B', rfl⟩ := isRegUnip_SL_of_matrix hB
    obtain ⟨C', rfl⟩ := isRegUnip_SL_of_matrix hC
    obtain ⟨P, hP⟩ := regUnip_conj_SL (by omega) hc hS hB
    obtain ⟨Q, hQ⟩ := regUnip_conj_SL (by omega) hc (isRegUnip_zpow_SL hS hε) hC
    refine ⟨P, Q, ?_⟩
    rw [hP, hQ]
    exact Subtype.ext (by simpa using hBC)

end CFSG.LeanEval.Ore.ExcResidue
