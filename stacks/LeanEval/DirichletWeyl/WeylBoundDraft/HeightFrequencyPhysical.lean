module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalSampledMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightFrequencyFullDyadic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HeightFrequencyPhysical
open Complex Real Set HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus)

/-- Full original physical plus/minus norm sum in the exact numerical low-frequency range. -/
theorem exists_sum_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    {L : ℝ} (hL : 0≤L) {ε : ℝ} (hε : 0<ε) :
    ∃η K : ℝ,0<η ∧ η≤1 ∧ 0<K ∧ ∀ (q : ℕ) [NeZero q],2≤q → q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T d : ℝ,1≤T → T≤q → 0<d →
      ∀S : Finset Index,(∀v∈S,∀i,(2 : ℝ)^(v i)≤(q : ℝ)^L) →
      (∀v∈S,HeightFrequencyFullDyadic.admissible q T η v) →
      ‖ActualPlusPhysicalSum.original χ T d S‖+‖ActualMinusPhysicalSum.original χ T d S‖≤K*T^38*(q : ℝ)^ε := by
  obtain ⟨η,K,hη,hη1,hK,hb⟩ := HeightFrequencyFullDyadic.exists_sum_bound hA hprime hL hε
  refine ⟨η,K,hη,hη1,hK,?_⟩
  intro q _ hq hc χ hχ T d hT hTq hd S hscale hadm
  exact (PhysicalSampledMass.norm_sum_le_mass χ hχ T d S).trans (hb q hq hc χ hχ T d hT hTq hd S hscale hadm)

end DirichletWeylBound.HeightFrequencyPhysical
