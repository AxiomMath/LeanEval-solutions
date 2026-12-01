module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SubgroupCompactPartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.ModularHeightCutoffCore

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SubgroupCutoffGreen
open HyperbolicQuotient CompactPoincareSeries CompactQuotientGreen Complex MeasureTheory
open ModularHeightCutoff ModularHeightCutoffCore
open scoped ContDiff ComplexConjugate

/-- Green exchange for the actual invariant height truncation on any finite-index effective
modular subgroup, with both quotient integrability statements proved. -/
theorem green (H : Subgroup EffectiveModular) [H.FiniteIndex] {Y : ℝ} (hY : 3 ≤ Y)
    (F G : UpperHalfPlane → ℂ) (hF : ContDiffOn ℝ ∞ (coord F) upper)
    (hG : ContDiffOn ℝ 2 (coord G) upper)
    (hFA : ∀ g : H, ∀ z, F (g • z) = F z)
    (hGA : ∀ g : H, ∀ z, G (g • z) = G z) :
    IntegrableOn (fun z => Delta (fun w => cutoff Y w*F w) z * conj (G z)) (subgroupDomain H) ∧
    IntegrableOn (fun z => cutoff Y z*F z*conj (Delta G z)) (subgroupDomain H) ∧
    (∫ z in subgroupDomain H, Delta (fun w => cutoff Y w*F w) z * conj (G z)) =
      ∫ z in subgroupDomain H, cutoff Y z*F z*conj (Delta G z) := by
  have hC : ContDiffOn ℝ ∞ (coord (fun z => cutoff Y z*F z)) upper :=
    (ModularHeightCutoff.smooth (by linarith : 0 < Y)).mul hF
  have hA : ∀ g : H, ∀ z, cutoff Y (g • z)*F (g • z) = cutoff Y z*F z := by
    intro g z
    rw [hFA]
    exact congrArg (fun w : ℂ => w*F z) (invariant_effective Y g.val z)
  have hcov : ∀ z, cutoff Y z*F z ≠ 0 → ∃ g : H, g • z ∈ core H Y := by
    intro z hz
    apply support_orbit_core H hY z
    intro he
    exact hz (by rw [he,zero_mul])
  obtain ⟨φ,hφs,hφ,he⟩ := SubgroupCompactPoincare.exists_seed H (fun z => cutoff Y z*F z)
    hC hA (core H Y) (compact_core H Y) hcov
  have h := SubgroupCompactPoincare.weak_green H hφs hφ hG hGA
  rwa [he] at h

end DirichletWeylBound.SubgroupCutoffGreen
