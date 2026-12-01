module

public import LeanEval.Ore.Lie.GLFactor.CoprimeWeak
public import LeanEval.Ore.Lie.GLCore.Bridge
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Adapter: `CycFact f P` (glcore) ⇒ the `GLF.weak_factor` form
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {n : ℕ} {K : Type} [Field K] [Finite K]

/-- in a finite field of odd order a product of two non-squares is a square. -/
theorem isSquare_mul_of_not_isSquare (h2 : (2 : K) ≠ 0) {a b : K} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    IsSquare (a * b) := by
  classical
  haveI := Fintype.ofFinite K
  have ha0 : a ≠ 0 := fun h => ha (h ▸ ⟨0, by simp⟩)
  have hb0 : b ≠ 0 := fun h => hb (h ▸ ⟨0, by simp⟩)
  have hchar : ringChar K ≠ 2 := by
    intro h
    apply h2
    have hk : ((2 : ℕ) : K) = 0 := (ringChar.spec K 2).2 (by rw [h])
    simpa using hk
  have hna := quadraticChar_neg_one_iff_not_isSquare.2 ha
  have hnb := quadraticChar_neg_one_iff_not_isSquare.2 hb
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha0 hb0), map_mul, hna, hnb]
  simp

/-- the adapter: a cyclic factorisation of `P` with `f` coprime to its reverse (no eigenvalue pair `λμ = 1`),
with `det s` a square and a unit of `K[s]` of non-square determinant (`c - s`), gives the `GLF` form. -/
theorem weak_factor_of_cycfact (h2 : (2 : K) ≠ 0) (P : GL (Fin n) K) (f : Polynomial K)
    (hf : GLCore.CycFact f (P : Matrix (Fin n) (Fin n) K))
    (hcop : IsCoprime f f.reverse) (hsqdet : IsSquare (((-1 : K)) ^ n * f.coeff 0))
    (hadj : ∃ c : K, f.eval c ≠ 0 ∧ ¬ IsSquare (f.eval c)) :
    ∃ s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      P = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  classical
  obtain ⟨s, g, hsC, hP⟩ := GLCore.cycFact_conj_form (Matrix.isUnits_det_units P) hf
  have hcs : (s : Matrix (Fin n) (Fin n) K).charpoly = f := hsC.1
  have hsU : IsUnit (s : Matrix (Fin n) (Fin n) K).det := Matrix.isUnits_det_units s
  have hW : WeakReg (s : Matrix (Fin n) (Fin n) K) := by
    refine weak_of_coprime_reverse _ hsU ?_
    rwa [hcs]
  have hcharconj : ∀ g' : GL (Fin n) K, ((g' * s * g'⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).charpoly = f := by
    intro g'
    rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
    rw [Matrix.charpoly_units_conj g' (s : Matrix (Fin n) (Fin n) K)]
    exact hcs
  have hdetS : (s : Matrix (Fin n) (Fin n) K).det = ((-1 : K)) ^ n * f.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hcs]; simp
  -- adjust the determinant of the conjugator
  obtain ⟨g₀, hg₀eq, hg₀sq⟩ : ∃ g₀ : GL (Fin n) K, g₀ * s * g₀⁻¹ = g * s * g⁻¹ ∧
      IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) := by
    by_cases hsq : IsSquare ((g : Matrix (Fin n) (Fin n) K).det)
    · exact ⟨g, rfl, hsq⟩
    · obtain ⟨c, hc0, hcn⟩ := hadj
      -- Z = c - s
      have hdetZ : ((c • (1 : Matrix (Fin n) (Fin n) K) - (s : Matrix (Fin n) (Fin n) K))).det = f.eval c := by
        rw [← hcs, Matrix.eval_charpoly]; simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
      have hZu : IsUnit (c • (1 : Matrix (Fin n) (Fin n) K) - (s : Matrix (Fin n) (Fin n) K)) := by
        rw [Matrix.isUnit_iff_isUnit_det, hdetZ]; exact isUnit_iff_ne_zero.2 hc0
      refine ⟨g * hZu.unit, ?_, ?_⟩
      · have hcomm : (hZu.unit : GL (Fin n) K) * s = s * hZu.unit := by
          apply Units.ext
          show (c • (1 : Matrix (Fin n) (Fin n) K) - (s : Matrix (Fin n) (Fin n) K)) * (s : Matrix (Fin n) (Fin n) K) =
            (s : Matrix (Fin n) (Fin n) K) * (c • (1 : Matrix (Fin n) (Fin n) K) - (s : Matrix (Fin n) (Fin n) K))
          simp [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul]
        calc g * hZu.unit * s * (g * hZu.unit)⁻¹ = g * (hZu.unit * s * hZu.unit⁻¹) * g⁻¹ := by group
          _ = g * s * g⁻¹ := by rw [hcomm]; group
      · rw [Units.val_mul, Matrix.det_mul]
        have : (hZu.unit : Matrix (Fin n) (Fin n) K).det = f.eval c := hdetZ
        rw [this]
        exact isSquare_mul_of_not_isSquare h2 hsq hcn
  refine ⟨s, g₀, hW, ?_, ?_, hg₀sq, ?_⟩
  · refine weak_of_coprime_reverse _ (Matrix.isUnits_det_units _) ?_
    rw [hcharconj g₀]; exact hcop
  · rw [hdetS]; exact hsqdet
  · apply Units.ext
    rw [hg₀eq]
    exact hP

end CFSG.LeanEval.Ore
