module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCompactCore
public import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TargetCompactExhaustion
open UpperHalfPlane MeasureTheory Set Filter CuspCompactCore
open scoped Topology

lemma monotone : Monotone (fun n : ℕ => truncated (n:ℝ)) := by
  intro m n hmn z hz
  exact ⟨hz.1,hz.2.trans (by exact_mod_cast hmn)⟩

lemma union_eq : (⋃n : ℕ,truncated (n:ℝ))=ModularGroup.fd := by
  ext z
  constructor
  · intro hz
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hz
    exact hn.1
  · intro hz
    obtain ⟨n,hn⟩ := exists_nat_ge z.im
    exact Set.mem_iUnion.mpr ⟨n,hz,hn⟩

lemma integral_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℍ → E) (hf : IntegrableOn f ModularGroup.fd) :
    Tendsto (fun n : ℕ => ∫τ in truncated (n:ℝ), f τ) atTop (𝓝 (∫τ in ModularGroup.fd, f τ)) := by
  have h := tendsto_setIntegral_of_monotone
    (fun n : ℕ => (truncated_compact (n:ℝ)).measurableSet) monotone
    (show IntegrableOn f (⋃n : ℕ,truncated (n:ℝ)) from union_eq.symm ▸ hf)
  simpa only [union_eq] using h

end DirichletWeylBound.TargetCompactExhaustion
