module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineSourceDual
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePrimeSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPrimeNeighborCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeDual
open TernaryTraceZero TernaryGaussianLattice TernaryThetaAffineSourceDual

/-- Clear the literal physical polar-dual denominators by the single scalar4N. -/
def clear (N : ℕ) (v : Fin 3→ℤ) : Fin 3→ℤ := ![v 0,2*v 1,2*(N:ℤ)*v 2]

lemma clear_add (N : ℕ) (v w : Fin 3→ℤ) : clear N (v+w)=clear N v+clear N w := by
  ext i
  fin_cases i <;> simp [clear,mul_add]

lemma clear_smul (N : ℕ) (s : ℤ) (v : Fin 3→ℤ) : clear N (s • v)=s • clear N v := by
  ext i
  fin_cases i <;> simp [clear] <;> ring

lemma clear_injective (N : ℕ) [NeZero N] : Function.Injective (clear N) := by
  intro v w h
  have hN : (N:ℤ)≠0 := by exact_mod_cast NeZero.ne N
  ext i
  fin_cases i
  · exact congrFun h 0
  · exact mul_left_cancel₀ (by norm_num : (2:ℤ)≠0) (congrFun h 1)
  · exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hN) (congrFun h 2)

lemma parameter_clear (N : ℕ) [NeZero N] (v : Fin 3→ℤ) :
    real (clear N v)=(4*(N:ℝ)) • parameter N v := by
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  rw [parameter_formula]
  ext i
  fin_cases i <;> simp [clear,real]
  all_goals field_simp
  all_goals ring

lemma parameter_eq (N : ℕ) [NeZero N] (v : Fin 3→ℤ) :
    parameter N v=(4*(N:ℝ))⁻¹ • real (clear N v) := by
  rw [parameter_clear,←mul_smul]
  rw [inv_mul_cancel₀ (mul_ne_zero (by norm_num) (by exact_mod_cast NeZero.ne N)),one_smul]

lemma quadratic_clear (N : ℕ) (v : Fin 3→ℤ) : quadratic (clear N v)=v 0^2+4*(N:ℤ)*v 1*v 2 := by
  simp [quadratic,clear]
  ring

lemma range_clear (N : ℕ) (v : Fin 3→ℤ) :
    v∈Set.range (clear N) ↔ (2:ℤ)∣v 1 ∧ (2*(N:ℤ))∣v 2 := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨⟨w 1,rfl⟩,⟨w 2,rfl⟩⟩
  · rintro ⟨⟨s,hs⟩,⟨u,hu⟩⟩
    refine ⟨![v 0,s,u],?_⟩
    ext i
    fin_cases i <;> simp [clear,hs,hu]

lemma good_denominator {p N : ℕ} (h : p.Coprime (2*N)) : p.Coprime (4*N) := by
  have h2 := h.of_dvd_right (dvd_mul_right 2 N)
  have hN := h.of_dvd_right (dvd_mul_left N 2)
  convert h2.mul_right (h2.mul_right hN) using 1
  omega

lemma reduce_clear_zero_iff (p N : ℕ) [Fact p.Prime] (h : p.Coprime (2*N)) (v : Fin 3→ℤ) :
    PrimeNeighborReduction.reduce p (clear N v)=0 ↔ PrimeNeighborReduction.reduce p v=0 := by
  have h2 : IsCoprime (p:ℤ) (2:ℤ) := (h.of_dvd_right (dvd_mul_right 2 N)).cast
  have hN : IsCoprime (p:ℤ) (2*(N:ℤ)) := by
    convert (h.cast : IsCoprime (p:ℤ) ((2*N:ℕ):ℤ)) using 1
    all_goals first | (norm_cast; done) | (push_cast; ring)
  rw [ActualPrimeNeighborCount.reduce_zero_iff,ActualPrimeNeighborCount.reduce_zero_iff]
  constructor
  · intro hv i
    fin_cases i
    · exact hv 0
    · exact h2.dvd_of_dvd_mul_left (hv 1)
    · exact hN.dvd_of_dvd_mul_left (hv 2)
  · intro hv i
    fin_cases i
    · exact hv 0
    · exact dvd_mul_of_dvd_right (hv 1) _
    · exact dvd_mul_of_dvd_right (hv 2) _

end DirichletWeylBound.FullThetaPrimeDual
