module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualMinusLinearTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualMinusFrequencyTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualMinusRangePartition
open NonoscillatoryDyadicAssembly (Index primal dual modulus)

/-- Center-large bands include the exact factor2 required by the physical modulus window. -/
def large (q T κ : ℝ) (S : Finset Index) : Finset Index := by
  classical
  exact S.filter (fun v => 2*T*q^κ≤NormalizedMinusEstimate.argumentScale (primal v) (modulus v))

def small (q T κ : ℝ) (S : Finset Index) : Finset Index := by
  classical
  exact S.filter (fun v => ¬2*T*q^κ≤NormalizedMinusEstimate.argumentScale (primal v) (modulus v))

/-- High-frequency bands within the complementary center-small range. -/
def high (q T κ : ℝ) (S : Finset Index) : Finset Index := by
  classical
  exact (small q T κ S).filter (MinusFrequencyBands.high q T κ)

/-- Actual remaining center/frequency range, before any conductor-threshold simplification. -/
def low (q T κ : ℝ) (S : Finset Index) : Finset Index := by
  classical
  exact (small q T κ S).filter (fun v => ¬MinusFrequencyBands.high q T κ v)

lemma mem_large {q T κ : ℝ} {S : Finset Index} {v : Index} :
    v∈large q T κ S ↔ v∈S ∧ 2*T*q^κ≤NormalizedMinusEstimate.argumentScale (primal v) (modulus v) := by
  classical
  exact Finset.mem_filter

lemma mem_small {q T κ : ℝ} {S : Finset Index} {v : Index} :
    v∈small q T κ S ↔ v∈S ∧ ¬2*T*q^κ≤NormalizedMinusEstimate.argumentScale (primal v) (modulus v) := by
  classical
  exact Finset.mem_filter

lemma mem_high {q T κ : ℝ} {S : Finset Index} {v : Index} :
    v∈high q T κ S ↔ v∈small q T κ S ∧ MinusFrequencyBands.high q T κ v := by
  classical
  exact Finset.mem_filter

lemma mem_low {q T κ : ℝ} {S : Finset Index} {v : Index} :
    v∈low q T κ S ↔ v∈small q T κ S ∧ ¬MinusFrequencyBands.high q T κ v := by
  classical
  exact Finset.mem_filter

/-- Exact remaining bounds; the factor2 is not removed without a separate conductor threshold. -/
lemma low_range {q T κ : ℝ} {S : Finset Index} {v : Index} (hv : v∈low q T κ S) :
    NormalizedMinusEstimate.argumentScale (primal v) (modulus v)≤2*T*q^κ ∧
    ∀i : Fin 3,dual v i*DyadicPoisson.scales (primal v) i/modulus v≤
      8*T*(1+NormalizedMinusEstimate.argumentScale (primal v) (modulus v))*q^κ := by
  refine ⟨le_of_lt (lt_of_not_ge (mem_small.mp (mem_low.mp hv).1).2),?_⟩
  intro i
  have hi := le_of_lt (lt_of_not_ge (fun hi => (mem_low.mp hv).2 ⟨i,hi⟩))
  unfold MinusFrequencyBands.safeFrequency at hi
  exact hi.trans_eq (by ring)

/-- Exact three-part partition of the genuine reflected-arithmetic normalized-minus sum. -/
theorem partition {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d κ : ℝ) (S : Finset Index) :
    ActualMinusPhysicalSum.original χ T d S=
      ActualMinusPhysicalSum.original χ T d (large q T κ S)+
      ActualMinusPhysicalSum.original χ T d (high q T κ S)+
      ActualMinusPhysicalSum.original χ T d (low q T κ S) := by
  classical
  have h₁ : ActualMinusPhysicalSum.original χ T d S=
      ActualMinusPhysicalSum.original χ T d (large q T κ S)+
      ActualMinusPhysicalSum.original χ T d (small q T κ S) := by
    unfold ActualMinusPhysicalSum.original large small
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h₂ : ActualMinusPhysicalSum.original χ T d (small q T κ S)=
      ActualMinusPhysicalSum.original χ T d (high q T κ S)+
      ActualMinusPhysicalSum.original χ T d (low q T κ S) := by
    unfold ActualMinusPhysicalSum.original high low
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [h₁,h₂]
  ring

/-- Both true discarded tails are uniformly negligible; the original is approximated by the exact low part. -/
theorem exists_approximation {L κ B : ℝ} (hL : 0≤L) (hκ : 0<κ) :
    ∃K : ℝ,0<K ∧ ∀ (q : ℕ) [NeZero q],2≤q → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀T d : ℝ,1≤T → T≤q → 0<d → ∀S : Finset Index,
      (∀v∈S,∀i,(2 : ℝ)^(v i)≤(q : ℝ)^L) →
      ActualMinusPhysicalSum.mass χ T d (large q T κ S)+ActualMinusPhysicalSum.mass χ T d (high q T κ S)≤K*(q : ℝ)^(-B) ∧
      ‖ActualMinusPhysicalSum.original χ T d S-ActualMinusPhysicalSum.original χ T d (low q T κ S)‖≤K*(q : ℝ)^(-B) := by
  obtain ⟨K₁,hK₁,hb₁⟩ := ActualMinusLinearTail.exists_conductor_saving (B := B) hL hκ
  obtain ⟨N,K₂,hK₂,_hN,hb₂⟩ := ActualMinusFrequencyTail.exists_conductor_saving (B := B) hL hκ
  refine ⟨K₁+K₂,add_pos hK₁ hK₂,?_⟩
  intro q _ hq χ hχ T d hT hTq hd S hscale
  have hlarge := hb₁ q hq χ hχ T d hT hTq hd (large q T κ S)
    (fun v hv => hscale v (mem_large.mp hv).1)
    (fun v hv => ActualMinusLinearTail.large_of_center v (mem_large.mp hv).2)
  have hhigh := hb₂ q hq χ hχ T d hT hTq hd (high q T κ S)
    (fun v hv => hscale v (mem_small.mp (mem_high.mp hv).1).1)
    (fun v hv => (mem_high.mp hv).2)
  refine ⟨by linarith [hlarge.1,hhigh.1],?_⟩
  rw [partition χ T d κ S,add_sub_cancel_right]
  exact (norm_add_le _ _).trans (by linarith [hlarge.2,hhigh.2])

end DirichletWeylBound.ActualMinusRangePartition
