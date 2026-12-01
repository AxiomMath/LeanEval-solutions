module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.DefinableLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.General
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.ZeroScheme
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.GysinZeroSectionDischarge
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeRegularSection

set_option maxSynthPendingDepth 3

/-!
# Sections vanishing on the base scheme of a good pair (KLOS 3.3.11, 3.3.12)

For a good pair `(f, g)` of sections of an ample invertible module `𝒪(E)` on a normal projective
geometrically integral `κ`-scheme `X` of dimension `≥ 2`, the sections vanishing on
`B = Z(f) ∩ Z(g)` are exactly `κ f + κ g`.

Plan (`blueprint/book-notes/ch2-4.md`, 3.3.12):
1. `zero_surjective_algebraMap` (3.3.12 (1)): `Z(g)` is geometrically reduced and geometrically
   connected, so `H⁰(Z(g), 𝒪) = κ`.  Uses: `X_κ̄` is `S₂` (normal), Cartier divisors in `S₂`
   schemes are `S₁`, Serre's `R₀ + S₁`, the Krull dimension count for the components of
   `Z(g) ∩ Z(f)`, and Stacks 33.48.3 = `Stacks.AmpleSectionConnected.connectedSpace_zeroScheme_of_isAmple`
   (+ `geometricallyConnected_zeroScheme_of_isAmple`).
2. `h1_injective` (3.3.11): the long exact cohomology sequence of `0 → 𝒪(-Z) → 𝒪 → 𝒪_Z → 0`.
3. `sections_vanishing_base` (3.3.12 (3)): Koszul complex `0 → L⁻¹ → 𝒪² → I_B ⊗ L → 0` exact
   (regular sequence), `H⁰(L⁻¹) = 0` (ample), `H⁰(I_B ⊗ L) = κ f + κ g`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

/-- KLOS 3.3.12 (1): if `(f, g)` is a good pair then `H⁰(Z(g), 𝒪) = κ`. -/
theorem SheafModel.zero_surjective_algebraMap [CharZero κ] (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : SheafModel S E) {f g : L κ E}
    (hfg : Mo.IsGoodPair f g) :
    Function.Surjective ((Scheme.ΓSpecIso (.of κ)).inv ≫ (Mo.zeroToSpec g).appTop).hom := by
  haveI := Mo.geometricallyReduced_zeroToSpec hnorm hdim hfg
  have hiso := (isIso_globalSections_iff_geometricallyConnected κ (Mo.zeroToSpec g)).2
    (Mo.geometricallyConnected_zeroToSpec hnorm hdim hfg)
  exact ((ConcreteCategory.bijective_of_isIso _)).2

/-- KLOS 3.3.12 (3), with 3.3.11 inside: the sections of `𝒪(E)` vanishing on the base locus
`B = Z(f) ∩ Z(g)` of a good pair are the members of the pencil `κ f + κ g`. -/
theorem SheafModel.mem_span_of_baseSupport [CharZero κ] (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : SheafModel S E) {f g : L κ E}
    (hfg : Mo.IsGoodPair f g) (h : L κ E)
    (hh : h = 0 ∨ Mo.baseSupport f g ⊆ (divisorOf (h : X.functionField) + E).supp) :
    h ∈ Submodule.span κ {f, g} := by
  classical
  rcases hh with rfl | hh
  · exact Submodule.zero_mem _
  by_cases h0 : h = 0
  · subst h0; exact Submodule.zero_mem _
  have hf0 : f ≠ 0 := hfg.1.ne_zero 0
  have hg0 : g ≠ 0 := hfg.1.ne_zero 1
  have hsupp : Mo.baseSupport f g ⊆ (zeroScheme X Mo.M (Mo.e h)).support := by
    rw [Mo.support_eq h h0]; exact hh
  have hle := Mo.comap_zeroScheme_le hfg h hsupp
  have hreg := Mo.isEffectiveCartierDivisor_comap hnorm hdim hfg
  have hgreg := Mo.isEffectiveCartierDivisor_zeroScheme hg0
  let ι := Mo.zeroι g
  have key : ∃ c : κ, ∃ c' : κ, Mo.e h = S.alg κ c • Mo.e f + S.alg κ c' • Mo.e g := by
    have hreg' : Stacks.Divisors.IsEffectiveCartierDivisor
        (zeroScheme (Mo.zero g) ((Scheme.Modules.pullback ι).obj Mo.M)
          (pullbackGlobalSections ι Mo.M (Mo.e f))) := by
      convert hreg using 1; exact Stacks.Divisors.zeroScheme_pullback ι Mo.M (Mo.e f)
    have hle' : zeroScheme (Mo.zero g) ((Scheme.Modules.pullback ι).obj Mo.M)
          (pullbackGlobalSections ι Mo.M (Mo.e h)) ≤
        zeroScheme (Mo.zero g) ((Scheme.Modules.pullback ι).obj Mo.M)
          (pullbackGlobalSections ι Mo.M (Mo.e f)) := by
      convert hle using 1 <;> exact Stacks.Divisors.zeroScheme_pullback ι Mo.M _
    obtain ⟨w, hw⟩ := exists_eq_smul_of_zeroScheme_le _ _ _ hreg' hle'
    obtain ⟨c, hc⟩ := Mo.zero_surjective_algebraMap hnorm hdim hfg w
    have hcw : ι.appTop (S.alg κ c) = w := by
      rw [← hc]
      simp [KStr.alg, SheafModel.zeroToSpec, ι, SheafModel.zeroι]
      try rfl
    have hzero : pullbackGlobalSections ι Mo.M (Mo.e h - S.alg κ c • Mo.e f) = 0 := by
      rw [map_sub, AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul, hcw, hw,
        sub_self]
    have hle2 : zeroScheme X Mo.M (Mo.e h - S.alg κ c • Mo.e f) ≤ zeroScheme X Mo.M (Mo.e g) := by
      rw [← Stacks.Divisors.comap_eq_bot_iff_le]
      show (zeroScheme X Mo.M _).comap (zeroScheme X Mo.M (Mo.e g)).subschemeι = ⊥
      rw [← Stacks.Divisors.zeroScheme_pullback]
      erw [hzero]
      exact Stacks.Divisors.zeroScheme_zero_eq_bot _
    obtain ⟨w', hw'⟩ := exists_eq_smul_of_zeroScheme_le _ _ _ hgreg hle2
    obtain ⟨c', hc'⟩ := S.surjective_alg w'
    refine ⟨c, c', ?_⟩
    rw [hc'] at *
    exact sub_eq_iff_eq_add'.1 hw'
  obtain ⟨c, c', hc⟩ := key
  have : h = c • f + c' • g := by
    apply Mo.e.injective
    rw [hc, map_add, Mo.e_smul, Mo.e_smul]
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))


end KLOS

end
