module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMeanL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspMeanTests
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroModeClosed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspMeanL2
open MeasureTheory CuspBandMeasure CuspBandRestriction CuspidalZeroMode CompactQuotientL2
open RationalCuspAtlas CuspNebentypus
open scoped ENNReal Topology
variable {q : ℕ} [NeZero q]

local instance horizontal_probability : IsProbabilityMeasure (volume.restrict (Set.Ico (0:ℝ) 1)) := ⟨by simp⟩

/-- The bounded L²-valued mean in the actual normalized local cusp chart. -/
def averaging (χ : DirichletCharacter ℂ q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    DomainL2 q →L[ℂ] Lp ℂ 2 (volume.restrict (Set.Icc a b)) :=
  (ProductMeanL2.averaging (volume.restrict (Set.Ico (0:ℝ) 1))
    (volume.restrict (Set.Icc a b))).comp (restriction χ σ ha hab)

/-- The bounded averaging map is literally the original horizontal cusp mean almost everywhere. -/
theorem averaging_ae (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    averaging χ σ ha hab f =ᵐ[volume.restrict (Set.Icc a b)]
      (fun y => ∫ x in Set.Ico (0:ℝ) 1,
        CuspTailEnergy.slice (q := q) (representative χ f) σ y x) :=
  (ProductMeanL2.averaging_ae (volume.restrict (Set.Ico (0:ℝ) 1))
    (volume.restrict (Set.Icc a b)) (restriction χ σ ha hab f)).trans
      (CuspMeanTests.means_ae χ f σ ha hab)

/-- Compatibility with every genuine measurable equivariant representative. -/
theorem averaging_representative (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hFm : Measurable F)
    (hFA : ∀ g : HyperbolicQuotient.effectiveGamma0 q, ∀ z,
      F (g • z) = EffectiveNebentypus.character χ g * F z)
    (hFL : MemLp F 2 (volume.restrict (HyperbolicQuotient.gamma0Domain q)))
    (σ : KloostermanCosets.SL2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    averaging χ σ ha hab (hFL.toLp F) =ᵐ[volume.restrict (Set.Icc a b)]
      (fun y => ∫ x in Set.Ico (0:ℝ) 1, CuspTailEnergy.slice (q := q) F σ y x) :=
  (ProductMeanL2.averaging_ae (volume.restrict (Set.Ico (0:ℝ) 1))
    (volume.restrict (Set.Icc a b)) (restriction χ σ ha hab (hFL.toLp F))).trans
      (ProductMeanL2.mean_congr (volume.restrict (Set.Ico (0:ℝ) 1))
        (volume.restrict (Set.Icc a b)) (restriction_representative χ F hFm hFA hFL σ ha hab))

/-- The original unchanged AEZeroMode condition kills the L²-valued mean at singular cusps. -/
theorem averaging_zero (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    (i : Orbits q) (hi : Singular χ (matrix i)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    averaging χ (matrix i) ha hab f = 0 := by
  apply Lp.ext
  have hsub : Set.Icc a b ⊆ Set.Ioi (0:ℝ) := fun y hy => ha.trans_le hy.1
  have hz := (hf i hi).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  filter_upwards [averaging_ae χ f (matrix i) ha hab, hz, Lp.coeFn_zero ℂ 2
    (volume.restrict (Set.Icc a b))] with y hy hm hzero
  exact hy.trans (hm.2.trans hzero.symm)

/-- Original L² convergence forces genuine singular mean errors to converge to zero.
No zero-mode condition is imposed on any term of the approximating sequence. -/
theorem tendsto_averaging_zero (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    (i : Orbits q) (hi : Singular χ (matrix i)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (s : ℕ → DomainL2 q) (hs : Filter.Tendsto s Filter.atTop (𝓝 f)) :
    Filter.Tendsto (fun n => averaging χ (matrix i) ha hab (s n)) Filter.atTop (𝓝 0) := by
  simpa only [averaging_zero χ f hf i hi ha hab, Function.comp_apply] using!
    (averaging χ (matrix i) ha hab).continuous.continuousAt.tendsto.comp hs

end DirichletWeylBound.CuspMeanL2
