module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryFrequencyCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.StationaryComplementGeometry

/-- Signed normalized frequencies of the literal cubic phase. -/
def parameters (s H : ℝ) (m : Fin 3→ℝ) : Fin 3→ℝ := fun i=>s*m i/H

/-- The complement of the plateau lies in the genuine strong-four nonstationary range. -/
lemma offstationary {s H : ℝ}(hs : s^2=1)(hH : 0<H)(m : Fin 3→ℝ)
    (hθ : StationaryFrequencyCutoff.theta (parameters s H m)≠1) :
    OffstationaryIntegral.Offstationary s H m := by
  by_contra hoff
  unfold OffstationaryIntegral.Offstationary OffstationarySlice.Offstationary at hoff
  push Not at hoff
  have hsabs : |s|=1 := by rcases sq_eq_one_iff.mp hs with rfl|rfl <;> norm_num
  have he (i : Fin 3) : s*m i=|m i| := by
    calc
      _ = |s*m i| := (abs_of_pos (hoff i).1).symm
      _ = _ := by rw [abs_mul,hsabs,one_mul]
  apply hθ
  apply StationaryFrequencyCutoff.theta_one
  constructor <;> intro i
  · change 1/4≤s*m i/H
    rw [he]
    exact (le_div_iff₀ hH).mpr (by linarith [(hoff i).2.1])
  · change s*m i/H≤4
    rw [he]
    exact (div_le_iff₀ hH).mpr (by linarith [(hoff i).2.2])

/-- Actual derivative gap, including positive frequencies on either side of the plateau. -/
theorem derivative_gap {s H : ℝ}(hs : s^2=1)(hH : 0<H)(m : Fin 3→ℝ)
    (hθ : StationaryFrequencyCutoff.theta (parameters s H m)≠1) :
    ∃k : Fin 3,∀A∈Icc (1/2:ℝ) 2,∀K u : ℝ,u∈Icc (1/2:ℝ) 2 →
      (H+|m k|)/16≤|deriv (TriplePhaseNonstationary.slicePhase s H A (m k) K) u| := by
  obtain ⟨k,hk⟩ := offstationary hs hH m hθ
  exact ⟨k,fun A hA K u hu=>OffstationarySlice.derivative_lower hs hH hA hk K hu⟩

lemma norm_complement (s H : ℝ)(m : Fin 3→ℝ) :
    ‖1-(StationaryFrequencyCutoff.theta (parameters s H m):ℂ)‖≤1 := by
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (StationaryFrequencyCutoff.complement_nonneg _)]
  exact StationaryFrequencyCutoff.complement_le_one _

/-- Literal complementary summand of the original cubic Fourier integral. -/
def remainder (s H c : ℝ)(m : Fin 3→ℝ)(a : TriplePhaseGeometry.Vector→ℂ) : ℂ :=
  (1-(StationaryFrequencyCutoff.theta (parameters s H m):ℂ))*TriplePhaseIntegral.integral s H c m a

/-- All-order decay with constants chosen before every original phase/amplitude parameter. -/
theorem exists_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀s H c : ℝ,∀m : Fin 3→ℝ,s^2=1 → 0<H → c≠0 →
    ∀a : TriplePhaseGeometry.Vector→ℂ,ContDiff ℝ ∞ a → Function.support a⊆TriplePhaseIntegral.unitBox →
    ∀B : ℝ,0≤B → (∀j≤N,∀x,‖iteratedFDeriv ℝ j a x‖≤B) →
      ‖remainder s H c m a‖≤C*B*(|c|/OffstationaryIntegral.frequencyScale H m)^N := by
  obtain ⟨C,hC,hb⟩ := OffstationaryIntegral.exists_bound N
  refine ⟨C,hC,?_⟩
  intro s H c m hs hH hc a ha hsa B hB hjet
  by_cases hθ : StationaryFrequencyCutoff.theta (parameters s H m)=1
  · simp only [remainder,hθ,Complex.ofReal_one,sub_self,zero_mul,norm_zero]
    have hF := OffstationaryIntegral.frequencyScale_pos hH m
    positivity
  · rw [remainder,norm_mul]
    calc
      _ ≤ 1*‖TriplePhaseIntegral.integral s H c m a‖ :=
        mul_le_mul_of_nonneg_right (norm_complement s H m) (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hb s H c m hs hH hc (offstationary hs hH m hθ) a ha hsa B hB hjet

end DirichletWeylBound.StationaryComplementGeometry
