module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped FourierTransform
namespace DirichletWeylBound.TripleStationaryMoments
open TriplePhaseStationaryGaussian TriplePhaseStationaryMoment

def moment (H : SchwartzMap Vector ℂ) (k : ℕ) : ℝ := ∫ ξ : Vector, ‖ξ‖^k*‖(𝓕 H) ξ‖

lemma integrable_moment (H : SchwartzMap Vector ℂ) (k : ℕ) : Integrable (fun ξ : Vector => ‖ξ‖^k*‖(𝓕 H) ξ‖) :=
  (𝓕 H).integrable_pow_mul volume k

/-- A Fourier moment of degree k requires only the actual spatial derivative masses through k+4 in dimension three. -/
theorem exists_moment_bound (k : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (H : SchwartzMap Vector ℂ) (B : ℝ), 0≤B →
      (∀ i≤k+4, derivativeMass H i≤B) → moment H k≤C*B := by
  let J : ℝ := ∫ ξ : Vector, (1+‖ξ‖)^(-4 : ℝ)
  let A : ℝ := 2^(k+4)*(k+5)
  have hJ : 0≤J := integral_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  have hA : 0≤A := by dsimp [A];positivity
  refine ⟨16*(1+A)*(J+1),by positivity,?_⟩
  intro H B hB hb
  have h0 (ξ : Vector) : ‖(𝓕 H) ξ‖≤B := by
    have h := fourier_power_bound H 0 ξ
    simp only [pow_zero,one_mul,Nat.zero_add,Finset.range_one,Finset.sum_singleton] at h
    exact h.trans (hb 0 (by omega))
  have hhigh (ξ : Vector) : ‖ξ‖^(k+4)*‖(𝓕 H) ξ‖≤A*B := by
    apply (fourier_power_bound H (k+4) ξ).trans
    calc
      _ ≤ 2^(k+4)*∑ _i ∈ Finset.range (k+4+1), B := by
        gcongr with i hi
        exact hb i (by have := Finset.mem_range.mp hi;omega)
      _ = _ := by simp [A];ring
  have hpoint (ξ : Vector) : ‖ξ‖^k*‖(𝓕 H) ξ‖≤16*(1+A)*B*(1+‖ξ‖)^(-4 : ℝ) := by
    have h := pow_mul_le_of_le_of_pow_mul_le (k := k) (l := 4)
      (norm_nonneg ξ) (norm_nonneg ((𝓕 H) ξ)) (h0 ξ) (hhigh ξ)
    calc
      _ ≤ 2^4*(B+A*B)*(1+‖ξ‖)^(-4 : ℝ) := by simpa only [Nat.cast_ofNat] using h
      _ = _ := by ring
  have hi : Integrable (fun ξ : Vector => (1+‖ξ‖)^(-4 : ℝ)) :=
    integrable_one_add_norm (by norm_num [TriplePhaseStationaryGaussian.Vector,ProductMellin.Space])
  calc
    moment H k ≤ ∫ ξ : Vector, 16*(1+A)*B*(1+‖ξ‖)^(-4 : ℝ) :=
      integral_mono (integrable_moment H k) (hi.const_mul _) hpoint
    _ = (16*(1+A)*B)*J := integral_const_mul _ _
    _ ≤ _ := by nlinarith

end DirichletWeylBound.TripleStationaryMoments
