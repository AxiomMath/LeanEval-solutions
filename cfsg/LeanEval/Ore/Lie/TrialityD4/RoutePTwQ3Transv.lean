module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Datum

/-!
# ³D₄(3) route P: transvection cores are `Levi ⟨1⟩`-conjugate to `ρ₁(u(1))`

A transvection `S ∈ SL₂(K)` (`S ≠ 1`, `tr S = 2`) is `P u(a) P⁻¹` (`transv_eq_conj`), and
`u(a) = diag(a,1) u(1) diag(a,1)⁻¹` is realised in `Levi ⟨1⟩` (`realised_all`).  Hence a datum for
`u(1)` gives one for every transvection (`datum_transv`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedD4 CFSG.ClassicalInvolution.G2D4Models Matrix

variable {K : Type} [Field K]

theorem transv_eq_conj {S : Matrix.SpecialLinearGroup (Fin 2) K} (h1 : S ≠ 1)
    (htr : (S : Matrix (Fin 2) (Fin 2) K) 0 0 + (S : Matrix (Fin 2) (Fin 2) K) 1 1 = 2) :
    ∃ (P : Matrix.SpecialLinearGroup (Fin 2) K) (a : Kˣ), S = P * uSL (a : K) * P⁻¹ := by
  have hdet : (S : Matrix (Fin 2) (Fin 2) K) 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by
    have := S.2; rw [det_fin_two] at this; exact this
  set p := (S : Matrix (Fin 2) (Fin 2) K) 0 0
  set q := (S : Matrix (Fin 2) (Fin 2) K) 0 1
  set r := (S : Matrix (Fin 2) (Fin 2) K) 1 0
  set s := (S : Matrix (Fin 2) (Fin 2) K) 1 1
  by_cases hr : r = 0
  · have hp : p = 1 := by
      have : (p - 1) ^ 2 = 0 := by
        have hs : s = 2 - p := by linear_combination htr
        rw [hr, hs] at hdet; linear_combination -hdet
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have hs : s = 1 := by linear_combination htr - hp
    have hq : q ≠ 0 := fun hq => h1 (Subtype.ext (by
      ext i j; fin_cases i <;> fin_cases j
      · exact hp
      · exact hq
      · exact hr
      · exact hs))
    refine ⟨1, Units.mk0 q hq, ?_⟩
    rw [one_mul, inv_one, mul_one]
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j
    · exact hp
    · simp [coe_uSL, q]
    · simpa [coe_uSL] using hr
    · exact hs
  · let P : Matrix.SpecialLinearGroup (Fin 2) K := ⟨!![p - 1, -1 / r; r, 0], by
      rw [det_fin_two_of]; field_simp; ring⟩
    refine ⟨P, Units.mk0 (-1 / r) (by simpa using hr), ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, Units.val_mk0, coe_uSL]
    have hS : (S : Matrix (Fin 2) (Fin 2) K) = !![p, q; r, s] := (eta_fin_two _)
    rw [hS]
    change !![p, q; r, s] * !![p - 1, -1 / r; r, 0] = !![p - 1, -1 / r; r, 0] * !![1, -1 / r; 0, 1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
      first | linear_combination p * htr - hdet | linear_combination htr | ring

theorem glConj_uSL_one (a : Kˣ) :
    glConjSL (CFSG.ClassicalInvolution.G2D4Models.diagGL a) (uSL (1 : K)) = uSL (a : K) := by
  apply Subtype.ext
  rw [glConjSL_coe]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [CFSG.ClassicalInvolution.G2D4Models.diagGL, coe_uSL, Matrix.mul_apply, Fin.sum_univ_two]

variable {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- **Transvection cores** reduce to `u(1)`. -/
theorem datum_transv [Finite K] (hu1 : CoverDatum hσ (uSL (1 : K)))
    {S : Matrix.SpecialLinearGroup (Fin 2) K} (h1 : S ≠ 1)
    (htr : (S : Matrix (Fin 2) (Fin 2) K) 0 0 + (S : Matrix (Fin 2) (Fin 2) K) 1 1 = 2) :
    CoverDatum hσ S := by
  obtain ⟨P, a, rfl⟩ := transv_eq_conj h1 htr
  obtain ⟨x, hx, hxc⟩ := realised_all hσ ⟨1, by decide⟩ (show (Apar σ ⟨1, by decide⟩)ˣ from a)
  have hxc' : x * slShort σ hσ (uSL (1 : K)) * x⁻¹ = slShort σ hσ (uSL (a : K)) := by
    rw [← glConj_uSL_one]; exact hxc (uSL 1)
  have hPL : slShort σ hσ P ∈ Levi hσ ⟨1, by decide⟩ :=
    (le_sup_left : (rho hσ ⟨1, by decide⟩).range ≤ Levi hσ ⟨1, by decide⟩) ⟨P, rfl⟩
  refine hu1.conj hσ (u := slShort σ hσ P * x) (mul_mem hPL hx) ?_
  change slShort σ hσ (P * uSL (a : K) * P⁻¹) =
    slShort σ hσ P * x * slShort σ hσ (uSL (1 : K)) * (slShort σ hσ P * x)⁻¹
  rw [map_mul, map_mul, map_inv, ← hxc']
  group

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
