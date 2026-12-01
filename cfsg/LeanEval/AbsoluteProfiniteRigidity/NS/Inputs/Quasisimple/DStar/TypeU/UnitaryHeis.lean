module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeU.UnitaryCore
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeU.Unitary2sq

/-!
# Unitary Heisenberg pair in `SU_d(q)` (node `qs-dstar-typeU-witness`)
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeU

open Matrix CFSG.LieType.Universal.Unitary NikolovSegal.Quasisimple.DStar.TypeA

variable {F : Type*} [Field F] {d : ℕ} [NeZero d]

theorem uni_Aw (σ : F ≃+* F) (w : F) (hw : σ w * w = 1) :
    conjTr σ (Aw d w) * Aw d w = 1 := by
  refine uni_mono σ ?_ ?_
  · intro j k hjk
    apply Fin.ext
    have := congrArg Fin.val hjk
    simp only [sh_val] at this
    have hj := j.2
    have hk := k.2
    rcases lt_or_ge (j.val + 1) d with h1 | h1 <;> rcases lt_or_ge (k.val + 1) d with h2 | h2
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this; omega
    · have : (k.val + 1) % d = 0 := by
        have : k.val + 1 = d := by omega
        rw [this, Nat.mod_self]
      rw [Nat.mod_eq_of_lt h1] at *; omega
    · have : (j.val + 1) % d = 0 := by
        have : j.val + 1 = d := by omega
        rw [this, Nat.mod_self]
      rw [Nat.mod_eq_of_lt h2] at *; omega
    · omega
  · intro j
    by_cases h : j.val + 1 = d <;> simp [wt, h, hw]

theorem uni_Dm (σ : F ≃+* F) (ζ : F) (hζ : σ ζ * ζ = 1) : conjTr σ (Dm d ζ) * Dm d ζ = 1 := by
  refine uni_diagonal σ fun j => ?_
  rw [map_pow, ← mul_pow, hζ, one_pow]

/-- A unitary Heisenberg-type pair in `SU_d(F)` with `B A = ζ A B`. -/
theorem uheis_pair [Finite F] {q : ℕ} (hcard : Nat.card F = q ^ 2) (hq : 2 ≤ q)
    (σ : F ≃+* F) (hσ : ∀ x, σ x = x ^ q) (ζ : F) (hζ : IsPrimitiveRoot ζ d)
    (hζq : ζ ^ (q + 1) = 1) :
    ∃ A B : Matrix (Fin d) (Fin d) F, A.det = 1 ∧ B.det = 1 ∧ conjTr σ A * A = 1 ∧
      conjTr σ B * B = 1 ∧ B * A = ζ • (A * B) := by
  have hζd : ζ ^ d = 1 := hζ.pow_eq_one
  have hζσ : σ ζ * ζ = 1 := by rw [hσ, ← pow_succ]; exact hζq
  rcases Nat.even_or_odd d with hd | hd
  · obtain ⟨h, hh⟩ := hd
    have hpos : 0 < h := by have := NeZero.pos d; omega
    haveI : NeZero h := ⟨hpos.ne'⟩
    subst hh
    have hζh : ζ ^ h = -1 := by
      have hsq : (ζ ^ h) ^ 2 = 1 := by rw [← pow_mul, mul_two]; exact hζd
      have hne : ζ ^ h ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hpos.ne' (by omega)
      have hm : (ζ ^ h - 1) * (ζ ^ h + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 hm with h1 | h1
      · exact absurd (sub_eq_zero.1 h1) hne
      · exact eq_neg_of_add_eq_zero_left h1
    have hqodd : Odd q := by
      have hne : (-1 : F) ≠ 1 := fun h1 => by
        rw [h1] at hζh
        exact hζ.pow_ne_one_of_pos_of_lt hpos.ne' (by omega) hζh
      have hc : ringChar F ≠ 2 := fun h2 => hne (neg_one_eq_one_iff.2 h2)
      haveI := Fintype.ofFinite F
      have h1 := FiniteField.odd_card_of_char_ne_two hc
      rw [Fintype.card_eq_nat_card, hcard] at h1
      by_contra hev
      have hev' : Even q := Nat.not_odd_iff_even.1 hev
      have : Even (q ^ 2) := (Nat.even_pow.2 ⟨hev', by norm_num⟩)
      rw [Nat.even_iff] at this
      omega
    obtain ⟨a, b, hab1, hab2, hab3⟩ := exists_ab hcard hq hqodd σ hσ ζ hζq
    refine ⟨Aw (h + h) (-1), Dm (h + h) ζ * Gm F h a b, ?_, ?_, ?_, ?_, ?_⟩
    · rw [det_Aw]
      have : Odd (h + h - 1) := ⟨h - 1, by omega⟩
      rw [this.neg_one_pow]; ring
    · rw [det_mul, det_Dm_even rfl ζ hζh, det_Gm, hab3, hζh]; ring
    · exact uni_Aw σ (-1) (by simp)
    · exact uni_mul σ (uni_Dm σ ζ hζσ) (uni_Gm σ h a b hab1 hab2)
    · rw [Matrix.mul_assoc, Gm_mul_Aw, ← Matrix.mul_assoc, Dm_mul_Aw ζ hζd, smul_mul_assoc,
        Matrix.mul_assoc]
  · refine ⟨Aw d 1, Dm d ζ, ?_, det_Dm_odd ζ hζd hd, uni_Aw σ 1 (by simp), uni_Dm σ ζ hζσ,
      Dm_mul_Aw ζ hζd 1⟩
    have hev : Even (d - 1) := by obtain ⟨k, hk⟩ := hd; exact ⟨k, by omega⟩
    rw [det_Aw, hev.neg_one_pow]; ring

end NikolovSegal.Quasisimple.DStar.TypeU
