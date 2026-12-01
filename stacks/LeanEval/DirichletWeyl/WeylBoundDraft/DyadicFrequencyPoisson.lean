module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteFrequencyWindow
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrequencyPoissonConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.DyadicFrequencyPoisson
open Complex Real ActualFrequencyTruncation

/-- An actual dyadic cutoff with a polynomial center bound, chosen using only q and M. -/
lemma exists_cutoff {q : ℕ} (hq : 2≤q) (M : ℕ) :
    ∃N : ℕ,2*(q:ℝ)^(M:ℝ)≤(2:ℝ)^N ∧ (2:ℝ)^N≤(q:ℝ)^((M+2:ℕ):ℝ) := by
  have hq2 : (2:ℝ)≤q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by linarith
  have hp : 1≤(q:ℝ)^M := one_le_pow₀ hq1
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (show (1:ℝ)≤2*(q:ℝ)^M by linarith) (by norm_num : (1:ℝ)<2)
  refine ⟨n+1,?_,?_⟩
  · simpa only [Real.rpow_natCast] using hn'.le
  · rw [Real.rpow_natCast]
    have hq4 : (4:ℝ)≤(q:ℝ)^2 := by nlinarith
    calc
      (2:ℝ)^(n+1) = 2^n*2 := pow_succ _ _
      _ ≤ (2*(q:ℝ)^M)*2 := mul_le_mul_of_nonneg_right hn (by norm_num)
      _ ≤ (q:ℝ)^M*(q:ℝ)^2 := by nlinarith [pow_nonneg (by positivity : (0:ℝ)≤q) M]
      _ = _ := (pow_add _ _ _).symm

/-- Both signs of the original normalized Poisson sum are approximated by true dyadic
frequency windows, with all zero patterns retained and an arbitrary conductor saving. -/
theorem exists_approximation {L B : ℝ} (hL : 0≤L) (hB : 0<B) :
    ∃M : ℕ,∃K : ℝ,0<K ∧ ∀(q : ℕ) [NeZero q],2≤q →
      ∃N : ℕ,(2:ℝ)^N≤(q:ℝ)^((M+2:ℕ):ℝ) ∧
      ∀(r : ℕ) [NeZero r],∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀T d : ℝ,1≤T → T≤q → 0<d → ((q*r:ℕ):ℝ)≤(q:ℝ)^L →
      ∀n : DyadicSeries.Scale,(∀i,DyadicPoisson.scales n i≤(q:ℝ)^L) → ∀b : Bool,
      ‖FrequencyPoissonConsumer.original (r := r) χ T d n b-
        ((∑'m,FiniteFrequencyWindow.zero (term (r := r) χ T d n b) m)+
          FiniteFrequencyWindow.dyadic N (term (r := r) χ T d n b))‖≤K*(q:ℝ)^(-B) := by
  obtain ⟨M,K,hK,h⟩ := ActualFrequencyTruncation.exists_truncation hL hB
  refine ⟨M,K,hK,?_⟩
  intro q _ hq
  obtain ⟨N,hN,hNcap⟩ := exists_cutoff hq M
  refine ⟨N,hNcap,?_⟩
  intro r _ χ hχ T d hT hTq hd hc n hn b
  obtain ⟨hs,_,_,hb⟩ := h q r hq χ hχ T d hT hTq hd hc n hn b
  rw [FrequencyPoissonConsumer.original_eq_tsum χ (by positivity) hd]
  exact (FiniteFrequencyWindow.norm_error_le hs N hN).trans hb

end DirichletWeylBound.DyadicFrequencyPoisson
