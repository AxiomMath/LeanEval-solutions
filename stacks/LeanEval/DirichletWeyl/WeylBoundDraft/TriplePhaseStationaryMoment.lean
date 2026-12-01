module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryGaussian
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform
namespace DirichletWeylBound.TriplePhaseStationaryMoment
open TriplePhaseStationaryGaussian

def secondMoment (H : SchwartzMap Vector ℂ) : ℝ := ∫ ξ : Vector, ‖ξ‖^2*‖(𝓕 H) ξ‖
def derivativeMass (H : SchwartzMap Vector ℂ) (n : ℕ) : ℝ := ∫ u : Vector, ‖iteratedFDeriv ℝ n H u‖

lemma integrable_secondMoment (H : SchwartzMap Vector ℂ) : Integrable (fun ξ : Vector => ‖ξ‖^2*‖(𝓕 H) ξ‖) :=
  (𝓕 H).integrable_pow_mul volume 2

lemma fourier_power_bound (H : SchwartzMap Vector ℂ) (n : ℕ) (ξ : Vector) :
    ‖ξ‖^n*‖(𝓕 H) ξ‖≤2^n*∑ i ∈ Finset.range (n+1), derivativeMass H i := by
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (N := ⊤) (H.smooth ⊤)
    (fun k i _ _ => H.integrable_pow_mul_iteratedFDeriv volume k i)
    (k := 0) (n := n) (by simp) (by simp) ξ
  simp [Function.Embedding.sectR_apply] at h
  exact h

/-- Six genuine spatial derivative masses bound the Fourier second moment in dimension three. -/
theorem exists_secondMoment_bound : ∃ C : ℝ, 0<C ∧
    ∀ (H : SchwartzMap Vector ℂ) (B : ℝ), 0≤B →
      (∀ i≤6, derivativeMass H i≤B) → secondMoment H≤C*B := by
  let J : ℝ := ∫ ξ : Vector, (1+‖ξ‖)^(-4 : ℝ)
  have hJ : 0≤J := integral_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  refine ⟨7184*(J+1),by positivity,fun H B hB hb => ?_⟩
  have h0 (ξ : Vector) : ‖(𝓕 H) ξ‖≤B := by
    have h := fourier_power_bound H 0 ξ
    simp only [pow_zero,one_mul,Nat.zero_add,Finset.range_one,Finset.sum_singleton] at h
    exact h.trans (hb 0 (by omega))
  have h6 (ξ : Vector) : ‖ξ‖^6*‖(𝓕 H) ξ‖≤448*B := by
    apply (fourier_power_bound H 6 ξ).trans
    calc
      _ ≤ 2^6*∑ _i ∈ Finset.range (6+1), B := by
        gcongr with i hi
        exact hb i (by have := Finset.mem_range.mp hi;omega)
      _ = _ := by norm_num;ring
  have hpoint (ξ : Vector) : ‖ξ‖^2*‖(𝓕 H) ξ‖≤7184*B*(1+‖ξ‖)^(-4 : ℝ) := by
    have h := pow_mul_le_of_le_of_pow_mul_le (k := 2) (l := 4)
      (norm_nonneg ξ) (norm_nonneg ((𝓕 H) ξ)) (h0 ξ) (h6 ξ)
    calc
      _ ≤ 2^4*(B+448*B)*(1+‖ξ‖)^(-4 : ℝ) := by simpa only [Nat.cast_ofNat] using h
      _ = _ := by ring
  have hi : Integrable (fun ξ : Vector => (1+‖ξ‖)^(-4 : ℝ)) :=
    integrable_one_add_norm (by norm_num [TriplePhaseStationaryGaussian.Vector,ProductMellin.Space])
  calc
    secondMoment H ≤ ∫ ξ : Vector, 7184*B*(1+‖ξ‖)^(-4 : ℝ) :=
      integral_mono (integrable_secondMoment H) (hi.const_mul _) hpoint
    _ = 7184*B*J := by rw [integral_const_mul]
    _ ≤ 7184*(J+1)*B := by nlinarith

end DirichletWeylBound.TriplePhaseStationaryMoment
