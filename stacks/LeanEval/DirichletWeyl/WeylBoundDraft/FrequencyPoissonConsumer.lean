module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualFrequencyTruncation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real
namespace DirichletWeylBound.FrequencyPoissonConsumer
open ActualFrequencyTruncation FrequencyLatticeTail
open KloostermanPoisson MultidimensionalPoisson

/-- The original spatial Poisson sum with its external Kuznetsov 1/c factor. -/
def original {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (minus : Bool) : ℂ :=
  (if minus then ∑'m : Fin 3 → ℤ,weightMinus (r := r) χ (frequencyVector m)*
    NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) n (latticePoint 3 1 m)
  else ∑'m : Fin 3 → ℤ,weightPlus (r := r) χ (frequencyVector m)*
    NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) n (latticePoint 3 1 m))/((q*r:ℕ):ℂ)

/-- Identification uses the genuine normalized Poisson formula for each sign. -/
lemma original_eq_tsum {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0<T) (hd : 0<d) (n : DyadicSeries.Scale) (b : Bool) :
    original (r := r) χ T d n b=∑'m,term (r := r) χ T d n b m := by
  cases b
  · simp only [original,Bool.false_eq_true,ite_false,NormalizedDyadicWeight.poisson_plus χ hT hd,
      tsum_div_const,term_plus]
  · simp only [original,ite_true,NormalizedDyadicWeight.poisson_minus χ hT hd,
      tsum_div_const,term_minus]

/-- Actual finite Poisson approximation, with a norm bound for the omitted whole lattice. -/
theorem exists_finite_approximation {L B : ℝ} (hL : 0≤L) (hB : 0<B) :
    ∃M : ℕ,∃K : ℝ,0<K ∧
    ∀(q r : ℕ) [NeZero q] [NeZero r],2≤q → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀T d : ℝ,1≤T → T≤q → 0<d → ((q*r:ℕ):ℝ)≤(q:ℝ)^L → ∀n : DyadicSeries.Scale,
    (∀i,DyadicPoisson.scales n i≤(q:ℝ)^L) → ∀b : Bool,
    original (r := r) χ T d n b=
      (∑m∈box ((q:ℝ)^(M:ℝ)),term (r := r) χ T d n b m)+
      (∑'m,tail ((q:ℝ)^(M:ℝ)) (term (r := r) χ T d n b) m) ∧
    ‖original (r := r) χ T d n b-
      ∑m∈box ((q:ℝ)^(M:ℝ)),term (r := r) χ T d n b m‖≤K*(q:ℝ)^(-B) := by
  obtain ⟨M,K,hK,h⟩ := exists_truncation hL hB
  refine ⟨M,K,hK,?_⟩
  intro q r _ _ hq χ hχ T d hT hTq hd hcq n hscale b
  obtain ⟨_,hs,he,hb⟩ := h q r hq χ hχ T d hT hTq hd hcq n hscale b
  rw [original_eq_tsum χ (by positivity) hd n b]
  refine ⟨he,?_⟩
  rw [he,add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hs).trans hb

end DirichletWeylBound.FrequencyPoissonConsumer
