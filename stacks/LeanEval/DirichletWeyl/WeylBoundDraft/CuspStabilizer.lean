module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspWidthArithmetic
public import Mathlib.NumberTheory.ModularForms.Cusps

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspStabilizer
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup KloostermanCosets CuspWidthArithmetic OnePoint
open scoped MatrixGroups

def cusp (σ : SL2) : OnePoint ℝ := mapGL ℝ σ • ∞

theorem infinity_iff (g : SL2) : mapGL ℝ g • (∞ : OnePoint ℝ) = ∞ ↔ g 1 0 = 0 := by
  rw [OnePoint.smul_infty_eq_self_iff]
  change ((g 1 0 : ℤ) : ℝ) = 0 ↔ _
  exact Int.cast_eq_zero

/-- The full integral infinity stabilizer includes the central sign. -/
theorem triangular_iff (g : SL2) : g 1 0 = 0 ↔ ∃ n : ℤ, g = translation n ∨ g = -translation n := by
  constructor
  · intro h0
    have hd : g 0 0 * g 1 1 = 1 := by
      have h := g.property
      simpa only [Matrix.det_fin_two, h0, mul_zero, sub_zero] using h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨ha,hd⟩ | ⟨ha,hd⟩
    · refine ⟨g 0 1,Or.inl ?_⟩
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [translation,ha,hd,h0]
    · refine ⟨-g 0 1,Or.inr ?_⟩
      apply Subtype.ext
      change g.val = -!![1,-g 0 1;0,1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha,hd,h0]
  · rintro ⟨n,rfl | rfl⟩
    · rfl
    · change (-!![1,n;0,1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
      simp

theorem fixes_conjugate_iff (σ g : SL2) :
    mapGL ℝ (σ⁻¹*g*σ) • (∞ : OnePoint ℝ) = ∞ ↔ mapGL ℝ g • cusp σ = cusp σ := by
  simp only [cusp, map_mul, map_inv, mul_smul, inv_smul_eq_iff]

/-- Every integral cusp stabilizer is a conjugate of signed integral translations. -/
theorem fixes_iff (σ g : SL2) :
    mapGL ℝ g • cusp σ = cusp σ ↔
      ∃ n : ℤ, g = conjugateTranslation σ n ∨ g = -conjugateTranslation σ n := by
  rw [← fixes_conjugate_iff, infinity_iff, triangular_iff]
  constructor
  · rintro ⟨n,hn | hn⟩
    · refine ⟨n,Or.inl ?_⟩
      calc g = σ*(σ⁻¹*g*σ)*σ⁻¹ := by group
           _ = conjugateTranslation σ n := by rw [hn]; rfl
    · refine ⟨n,Or.inr ?_⟩
      calc g = σ*(σ⁻¹*g*σ)*σ⁻¹ := by group
           _ = -conjugateTranslation σ n := by rw [hn]; simp only [conjugateTranslation,mul_neg,neg_mul]
  · rintro ⟨n,hn | hn⟩
    · refine ⟨n,Or.inl ?_⟩
      rw [hn,conjugateTranslation]
      group
    · refine ⟨n,Or.inr ?_⟩
      rw [hn,conjugateTranslation]
      simp only [mul_neg,neg_mul]
      congr 1
      group

/-- Stabilizer of the actual cusp under the actual Gamma0 group. -/
def stabilizer (q : ℕ) (σ : SL2) : Subgroup (Gamma0 q) :=
  (MulAction.stabilizer (GL (Fin 2) ℝ) (cusp σ)).comap ((mapGL ℝ).comp (Gamma0 q).subtype)

theorem mem_stabilizer_iff {q : ℕ} (σ : SL2) (g : Gamma0 q) :
    g ∈ stabilizer q σ ↔ mapGL ℝ g.val • cusp σ = cusp σ := Iff.rfl

/-- The exact positive-width generator in Gamma0(q). -/
def generator (q : ℕ) [NeZero q] (σ : SL2) : Gamma0 q :=
  ⟨conjugateTranslation σ (width q σ), (conjugate_mem_iff q σ _).mpr dvd_rfl⟩

theorem generator_zpow (q : ℕ) [NeZero q] (σ : SL2) (n : ℤ) :
    ((generator q σ)^n).val = conjugateTranslation σ ((width q σ : ℤ)*n) := by
  change (conjugateTranslation σ (width q σ))^n = _
  simp only [conjugateTranslation, translation_eq_T_zpow, conj_zpow, _root_.zpow_mul]

theorem generator_mem (q : ℕ) [NeZero q] (σ : SL2) : generator q σ ∈ stabilizer q σ := by
  rw [mem_stabilizer_iff, fixes_iff]
  exact ⟨width q σ,Or.inl rfl⟩

/-- The full stabilizer is exactly the width-generator powers and their central negatives. -/
theorem stabilizer_shape (q : ℕ) [NeZero q] (σ : SL2) (g : Gamma0 q) :
    g ∈ stabilizer q σ ↔ ∃ n : ℤ, g = (generator q σ)^n ∨ g = minusIdentity q * (generator q σ)^n := by
  rw [mem_stabilizer_iff, fixes_iff]
  constructor
  · rintro ⟨n,hn | hn⟩
    · have hm : conjugateTranslation σ n ∈ Gamma0 q := hn ▸ g.property
      obtain ⟨k,hk⟩ := (conjugate_mem_iff q σ n).mp hm
      refine ⟨k,Or.inl (Subtype.ext ?_)⟩
      rw [generator_zpow,hn,hk]
    · have hm : conjugateTranslation σ n ∈ Gamma0 q := by
        have h := g.property
        rw [hn] at h
        simpa [Gamma0_mem] using h
      obtain ⟨k,hk⟩ := (conjugate_mem_iff q σ n).mp hm
      refine ⟨k,Or.inr (Subtype.ext ?_)⟩
      change g.val = (-1:SL2) * ((generator q σ)^k).val
      rw [generator_zpow,hn,hk,neg_one_mul]
  · rintro ⟨n,rfl | rfl⟩
    · exact ⟨(width q σ : ℤ)*n,Or.inl (generator_zpow q σ n)⟩
    · refine ⟨(width q σ : ℤ)*n,Or.inr ?_⟩
      change (-1:SL2) * ((generator q σ)^n).val = _
      rw [generator_zpow,neg_one_mul]

end DirichletWeylBound.CuspStabilizer
