module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DivisorBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortZeroLoss
open Real

/-- The exact conductor, family, frequency and divisor losses fit the short geometric target.
The width choice is uniform for every epsilon0 up to the displayed positive epsilon maximum. -/
theorem exists_bound (η : ℝ) (hη : 0<η) :
    ∃ε εmax K : ℝ,0<ε ∧ 0<εmax ∧ εmax≤1/2 ∧ 0<K ∧
      ∀q : ℕ,0<q → ∀T ε0 : ℝ,1≤T → 0<ε0 → ε0≤εmax →
      (q:ℝ)^ε*((q:ℝ)*T)^ε*(T^ε0)*T*(((q:ℝ)*T)^ε)^4*(q.divisors.card:ℝ)^2≤
        K*(q:ℝ)^η*T^(1+η) := by
  let ε := η/16
  have hε : 0<ε := by dsimp [ε];positivity
  obtain ⟨K,hK,hdiv⟩ := DivisorBound.exists_divisor_subpower ε hε
  refine ⟨ε,min (1/2) (η/2),K^2,hε,lt_min (by norm_num) (by positivity),min_le_left _ _,by positivity,?_⟩
  intro q hq T ε0 hT hε0 hεmax
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hT0 : 0<T := by linarith
  have he0 : ε0≤η/2 := hεmax.trans (min_le_right _ _)
  have heq : 8*ε≤η := by dsimp [ε];linarith
  have heT : 5*ε+ε0+1≤1+η := by dsimp [ε];linarith
  calc
    _ ≤ (q:ℝ)^ε*((q:ℝ)*T)^ε*(T^ε0)*T*(((q:ℝ)*T)^ε)^4*(K*(q:ℝ)^ε)^2 := by
      gcongr
      exact hdiv q hq
    _ = K^2*(q:ℝ)^(8*ε)*T^(5*ε+ε0+1) := by
      rw [mul_pow,←Real.rpow_mul_natCast (mul_pos hq0 hT0).le,←Real.rpow_mul_natCast hq0.le]
      rw [Real.mul_rpow hq0.le hT0.le,Real.mul_rpow hq0.le hT0.le]
      calc
        _ = K^2*((q:ℝ)^ε*(q:ℝ)^ε*(q:ℝ)^(ε*4)*(q:ℝ)^(ε*2))*
            (T^ε*T^(ε*4)*T^ε0*T^(1:ℝ)) := by rw [Real.rpow_one];ring
        _ = _ := by
          rw [←Real.rpow_add hq0,←Real.rpow_add hq0,←Real.rpow_add hq0,
            ←Real.rpow_add hT0,←Real.rpow_add hT0,←Real.rpow_add hT0]
          congr 2 <;> ring
    _ ≤ _ := by gcongr

end DirichletWeylBound.AdmissibleShortZeroLoss
