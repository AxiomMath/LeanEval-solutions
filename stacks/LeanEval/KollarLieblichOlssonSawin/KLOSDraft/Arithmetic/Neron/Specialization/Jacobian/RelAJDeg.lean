module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.DegreeConstancy

set_option maxSynthPendingDepth 3

/-!
# Degree function on `Pic T` along a chart, and base change of fibres (helpers for `exists_relAJ`)

* `baseFibreMap`: the map `T_{ψ'} ⟶ T_ψ` induced by a field map `ρ : L → L'` with `ρ ∘ ψ = ψ'`.
* `RelAJ.deg`: the generic degree `Pic T →+ ℤ`; `RelAJ.mem_picDegZero_iff`: `x|T_ψ` has degree `0`
  iff `deg x = 0` (constancy of the fibre degree over the connected `Spec k[X]_f`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]}

/-- The map `T_{ψ'} ⟶ T_ψ` induced by `ρ : L → L'` with `ρ ∘ ψ = ψ'`. -/
def baseFibreMap (c : Chart p f) (π : T ⟶ U) {L L' : Type u} [Field L] [Field L']
    {ψ : Localization.Away f →+* L} {ψ' : Localization.Away f →+* L'} (ρ : L →+* L')
    (h : ρ.comp ψ = ψ') : baseFibre c π ψ' ⟶ baseFibre c π ψ :=
  pullback.map π (Spec.map (CommRingCat.ofHom ψ') ≫ c.ι) π (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι)
    (𝟙 _) (Spec.map (CommRingCat.ofHom ρ)) (𝟙 _) (by simp) (by
      simp only [Category.comp_id, ← Category.assoc, ← Spec.map_comp]
      congr 2
      rw [← h]; rfl)

@[reassoc (attr := simp)]
theorem baseFibreMap_ι (c : Chart p f) (π : T ⟶ U) {L L' : Type u} [Field L] [Field L']
    {ψ : Localization.Away f →+* L} {ψ' : Localization.Away f →+* L'} (ρ : L →+* L')
    (h : ρ.comp ψ = ψ') : baseFibreMap c π ρ h ≫ baseFibreι c π ψ = baseFibreι c π ψ' := by
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)

@[reassoc (attr := simp)]
theorem baseFibreMap_π (c : Chart p f) (π : T ⟶ U) {L L' : Type u} [Field L] [Field L']
    {ψ : Localization.Away f →+* L} {ψ' : Localization.Away f →+* L'} (ρ : L →+* L')
    (h : ρ.comp ψ = ψ') : baseFibreMap c π ρ h ≫ baseFibreπ c π ψ =
      baseFibreπ c π ψ' ≫ Spec.map (CommRingCat.ofHom ρ) := by
  exact pullback.lift_snd _ _ _


section Deg

variable (c : Chart p f) (π : T ⟶ U) [SmoothOfRelativeDimension 1 π] [Flat π] [IsProper π]

/-- The degree of a class of `Pic T` on the fibre `T_ψ`, as the relative degree function evaluated at
the image point of `ψ`. -/
def degAt {L : Type u} [Field L] (ψ : Localization.Away f →+* L) : T.picardGroup →+ ℤ :=
  (Pi.evalAddMonoidHom (fun _ : U => ℤ)
    (c.ι (Spec.map (CommRingCat.ofHom ψ) (IsLocalRing.closedPoint L)))).comp
    (relativeInvertibleDegreeHom π (DegConst.topologicalKrullDim_fiber_le_one_of_smooth π))

theorem degAt_eq_degAt (hf : f ≠ 0) (hfp : FinitePresentation π) {L L' : Type u} [Field L] [Field L']
    (ψ : Localization.Away f →+* L) (ψ' : Localization.Away f →+* L') (x : T.picardGroup) :
    degAt c π ψ x = degAt c π ψ' x := by
  haveI := isDomain_away hf
  have hdim := DegConst.topologicalKrullDim_fiber_le_one_of_smooth π
  have hlc := isLocallyConstant_relativeInvertibleDegreeHom π hfp hdim x
  have hlc' : IsLocallyConstant (fun w : Spec (CommRingCat.of (Localization.Away f)) =>
      relativeInvertibleDegreeHom π hdim x (c.ι w)) := hlc.comp_continuous c.ι.continuous
  exact hlc'.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)

theorem mem_picDegZero_iff_degAt {L : Type u} [Field L] (ψ : Localization.Away f →+* L)
    (x : T.picardGroup) :
    pullbackPicardHom (baseFibreι c π ψ) x ∈ picDegZero (baseFibreπ c π ψ) ↔ degAt c π ψ x = 0 := by
  have hdim := DegConst.topologicalKrullDim_fiber_le_one_of_smooth π
  haveI hp : IsProper (baseFibreπ c π ψ) := inferInstanceAs (IsProper (pullback.snd _ _))
  haveI hsm := DegConst.smoothOfRelativeDimension_snd π (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι)
  have hd : topologicalKrullDim (baseFibre c π ψ) ≤ 1 :=
    @DegConst.topologicalKrullDim_le_one_of_smooth _ _ _ (pullback.snd π _) hsm
  have e := DegConst.ofSchemeDegree_pullback_eq π hdim (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι) hd x
    (IsLocalRing.closedPoint L)
  rw [picDegZero]
  simp only [AddSubgroup.mem_iInf]
  constructor
  · intro H
    have := H hp hd
    rw [AddMonoidHom.mem_ker, DegConst.pullbackPicardHom_eq_schemePullbackClass] at this
    exact e.symm.trans this
  · intro H hp' hd'
    rw [AddMonoidHom.mem_ker, DegConst.pullbackPicardHom_eq_schemePullbackClass]
    exact e.trans H

end Deg

end KLOS.Neron.Spec

end
