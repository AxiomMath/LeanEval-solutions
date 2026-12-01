module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPlusFrequencyTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualPlusFrequencyPartition
open NonoscillatoryDyadicAssembly (Index primal dual modulus)

/-- Actual high-frequency bands, using the fixed factor8 and the natural scale T+X. -/
def high (q T κ : ℝ) (S : Finset Index) : Finset Index := by
  classical
  exact S.filter (PlusFrequencyBands.high q T κ)

/-- Every other finite-index band; no height or argument scale is discarded. -/
def low (q T κ : ℝ) (S : Finset Index) : Finset Index := by
  classical
  exact S.filter (fun v => ¬PlusFrequencyBands.high q T κ v)

lemma mem_high {q T κ : ℝ} {S : Finset Index} {v : Index} :
    v∈high q T κ S ↔ v∈S ∧ PlusFrequencyBands.high q T κ v := by
  classical
  exact Finset.mem_filter

lemma mem_low {q T κ : ℝ} {S : Finset Index} {v : Index} :
    v∈low q T κ S ↔ v∈S ∧ ¬PlusFrequencyBands.high q T κ v := by
  classical
  exact Finset.mem_filter

/-- Complementary bands have every center frequency bounded at the original natural scale. -/
lemma low_frequency {q T κ : ℝ} {S : Finset Index} {v : Index} (hv : v∈low q T κ S) (i : Fin 3) :
    dual v i*DyadicPoisson.scales (primal v) i/modulus v≤
      8*(T+NormalizedMinusEstimate.argumentScale (primal v) (modulus v))*q^κ := by
  exact le_of_lt (lt_of_not_ge (fun hi => (mem_low.mp hv).2 ⟨i,hi⟩))

/-- Exact finite-index partition of the literal normalized-plus complete arithmetic sum. -/
theorem partition {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d κ : ℝ) (S : Finset Index) :
    ActualPlusPhysicalSum.original χ T d S=
      ActualPlusPhysicalSum.original χ T d (high q T κ S)+ActualPlusPhysicalSum.original χ T d (low q T κ S) := by
  classical
  unfold ActualPlusPhysicalSum.original high low
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- Any bounded finite physical index set is its low-frequency part plus a negligible actual tail. -/
theorem exists_approximation {L κ B : ℝ} (hL : 0≤L) (hκ : 0<κ) :
    ∃ N : ℕ,∃K : ℝ,0<K ∧ 10*L+3+B≤κ*((N : ℝ)+1) ∧
      ∀ (q : ℕ) [NeZero q],2≤q → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀T d : ℝ,1≤T → T≤q → 0<d → ∀S : Finset Index,
      (∀v∈S,∀i,(2 : ℝ)^(v i)≤(q : ℝ)^L) →
      ActualPlusFrequencyTail.mass χ T d (high q T κ S)≤K*(q : ℝ)^(-B) ∧
      ‖ActualPlusPhysicalSum.original χ T d S-ActualPlusPhysicalSum.original χ T d (low q T κ S)‖≤K*(q : ℝ)^(-B) := by
  obtain ⟨N,K,hK,hN,hb⟩ := ActualPlusFrequencyTail.exists_conductor_saving (B := B) hL hκ
  refine ⟨N,K,hK,hN,?_⟩
  intro q _ hq χ hχ T d hT hTq hd S hscale
  have h := hb q hq χ hχ T d hT hTq hd (high q T κ S)
    (fun v hv => hscale v (mem_high.mp hv).1) (fun v hv => (mem_high.mp hv).2)
  refine ⟨h.1,?_⟩
  rw [partition χ T d κ S,add_sub_cancel_right]
  exact h.2

end DirichletWeylBound.ActualPlusFrequencyPartition
