module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPlusFrequencyPartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualMinusRangePartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalRangeThreshold
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightFrequencyDyadic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualLowRangePartition
open Complex Real
open NonoscillatoryDyadicAssembly (Index primal dual modulus)

def plusLarge (q T κ : ℝ) (S : Finset Index) : Finset Index := by
  classical
  exact S.filter (fun v => 2*T^2*q^κ≤NormalizedMinusEstimate.argumentScale (primal v) (modulus v))

def plusSmall (q T κ : ℝ) (S : Finset Index) : Finset Index := by
  classical
  exact S.filter (fun v => ¬2*T^2*q^κ≤NormalizedMinusEstimate.argumentScale (primal v) (modulus v))

def plusLow (q T κ : ℝ) (S : Finset Index) : Finset Index :=
  ActualPlusFrequencyPartition.low q T κ (plusSmall q T κ S)

theorem mem_plusLarge {q T κ : ℝ} {S : Finset Index} {v : Index} :
    v∈plusLarge q T κ S ↔ v∈S ∧ 2*T^2*q^κ≤NormalizedMinusEstimate.argumentScale (primal v) (modulus v) := by
  classical
  exact Finset.mem_filter

theorem mem_plusSmall {q T κ : ℝ} {S : Finset Index} {v : Index} :
    v∈plusSmall q T κ S ↔ v∈S ∧ ¬2*T^2*q^κ≤NormalizedMinusEstimate.argumentScale (primal v) (modulus v) := by
  classical
  exact Finset.mem_filter

theorem plusLow_subset (q T κ : ℝ) (S : Finset Index) : plusLow q T κ S⊆S := by
  intro v hv
  exact (mem_plusSmall.mp (ActualPlusFrequencyPartition.mem_low.mp hv).1).1

theorem minusLow_subset (q T κ : ℝ) (S : Finset Index) : ActualMinusRangePartition.low q T κ S⊆S := by
  intro v hv
  exact (ActualMinusRangePartition.mem_small.mp (ActualMinusRangePartition.mem_low.mp hv).1).1

/-- Exact split of the full original plus sum into center-large and center-small pieces. -/
theorem plus_partition {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d κ : ℝ) (S : Finset Index) :
    ActualPlusPhysicalSum.original χ T d S=
      ActualPlusPhysicalSum.original χ T d (plusLarge q T κ S)+
      ActualPlusPhysicalSum.original χ T d (plusSmall q T κ S) := by
  classical
  unfold ActualPlusPhysicalSum.original plusLarge plusSmall
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- The original plus sum is approximated by the actual large part and low-frequency small part. -/
theorem exists_plus_approximation {L κ B : ℝ} (hL : 0≤L) (hκ : 0<κ) :
    ∃ K : ℝ,0<K ∧ ∀ (q : ℕ) [NeZero q],2≤q → ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀ T d : ℝ,1≤T → T≤q → 0<d → ∀ S : Finset Index,
      (∀ v∈S,∀ i,(2:ℝ)^(v i)≤(q:ℝ)^L) →
      ‖ActualPlusPhysicalSum.original χ T d S-
        (ActualPlusPhysicalSum.original χ T d (plusLarge q T κ S)+
         ActualPlusPhysicalSum.original χ T d (plusLow q T κ S))‖≤K*(q:ℝ)^(-B) := by
  obtain ⟨N,K,hK,_hN,hb⟩ := ActualPlusFrequencyPartition.exists_approximation (B := B) hL hκ
  refine ⟨K,hK,?_⟩
  intro q _ hq χ hχ T d hT hTq hd S hscale
  have hh := (hb q hq χ hχ T d hT hTq hd (plusSmall q T κ S)
    (fun v hv => hscale v (mem_plusSmall.mp hv).1)).2
  rw [plus_partition χ T d κ S]
  convert hh using 1
  congr 1
  unfold plusLow
  ring

/-- Every retained small plus band meets the generalized frequency range above the threshold. -/
theorem plusLow_admissible {Q T κ η : ℝ} (hQ : 1≤Q) (hT : 1≤T) (hκ : 0≤κ)
    (hκη : 3*κ≤η) (hp : 2≤Q^κ) {S : Finset Index} {v : Index} (hv : v∈plusLow Q T κ S) :
    HeightFrequencyDyadic.admissible Q T η v := by
  have hx : NormalizedMinusEstimate.argumentScale (primal v) (modulus v)≤2*T^2*Q^κ :=
    le_of_lt (lt_of_not_ge (mem_plusSmall.mp (ActualPlusFrequencyPartition.mem_low.mp hv).1).2)
  have hh (i : Fin 3) := PhysicalRangeThreshold.plus_range hQ hT hκ hκη hp hx
    (ActualPlusFrequencyPartition.low_frequency hv i)
  refine ⟨(hh 0).1,?_⟩
  intro i
  simpa only [RescaledFourierProfile.frequencyScale,mul_comm] using (hh i).2

/-- Every retained small minus band meets the same range; no T factor has been suppressed. -/
theorem minusLow_admissible {Q T κ η : ℝ} (hQ : 1≤Q) (hT : 1≤T) (hκ : 0≤κ)
    (hκη : 3*κ≤η) (hp : 2≤Q^κ) {S : Finset Index} {v : Index}
    (hv : v∈ActualMinusRangePartition.low Q T κ S) : HeightFrequencyDyadic.admissible Q T η v := by
  have hr := ActualMinusRangePartition.low_range hv
  have hh (i : Fin 3) := PhysicalRangeThreshold.minus_range hQ hT hκ hκη hp hr.1 (hr.2 i)
  refine ⟨(hh 0).1,?_⟩
  intro i
  simpa only [RescaledFourierProfile.frequencyScale,mul_comm] using (hh i).2

end DirichletWeylBound.ActualLowRangePartition
