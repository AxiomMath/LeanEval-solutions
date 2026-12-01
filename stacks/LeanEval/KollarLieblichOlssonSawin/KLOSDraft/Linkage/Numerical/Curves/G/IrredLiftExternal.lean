module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.GLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.IrredLiftCore
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniCutStep
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample

set_option maxSynthPendingDepth 3

/-!
# Serre-type inputs for (GB)

Statements about `Nt L M = L^{⊗ M}` (Stacks' `Invertible.tensorPower`):

* `finiteDimensional_globalSections`: finite-dimensionality of `Γ(X, N)` (proved).
* `exists_vanishing_generated` (**EXTERNAL**, Stacks 0FD5 / 01Q3): for `M ≫ 0` the sections of
  `L^M` vanishing on a closed subscheme `W` generate `L^M` off `W`.
* `exists_vanishing_imageDimGE` (**EXTERNAL**): for `M ≫ 0` the system of sections vanishing on a
  proper closed subscheme `W` of a variety of dimension `≥ 2` has image of dimension `≥ 2`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow KLOS.Bertini KLOS

universe u

namespace KLOS.GProofs.IrredLift

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- `Γ(X, N)` is finite dimensional for an invertible module `N` on a proper `k`-scheme. -/
theorem finiteDimensional_globalSections (N : X.Modules) [Stacks.Ample.IsInvertibleModule X N] :
    FiniteDimensional k (Stacks.Bertini.globalSections k f N) := by
  have : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N :=
    inferInstance
  have : N.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
  exact LinearEquiv.finiteDimensional
    (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f N).symm

section External

variable (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- For `M ≫ 0` the sections of `L^M` vanishing on the closed subscheme `W` generate `L^M` at every
point off `W` (Stacks 0FD5 / 01Q3: `I_W ⊗ L^M` is globally generated for `M ≫ 0`), in the family
`Stacks.Ample.tensorPowModule`. -/
theorem exists_vanishing_generated_pow [Stacks.Ample.IsInvertibleModule X L]
    (hA : Stacks.Ample.IsAmple X L) (W : X.IdealSheafData) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x : X, x ∉ (W.support : Set X) →
      ∃ s ∈ Stacks.SectionsVanishingOnSubscheme.vanishingSections k f W L (M : ℤ),
        x ∉ KLOS.Bertini.zeroLocus (Stacks.Ample.tensorPowModule X L (M : ℤ))
          (s : Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L (M : ℤ))) := by
  obtain ⟨n₀, hn₀⟩ :=
    Stacks.SectionsVanishingOnSubscheme.exists_bound_generatesOffSupport k f W L hA
  refine ⟨n₀.toNat, fun M hM x hx => ?_⟩
  have hgen := hn₀ (M : ℤ) (by omega)
  haveI : Stacks.Ample.IsInvertibleModule X (Stacks.Ample.tensorPowModule X L (M : ℤ)) :=
    inferInstance
  obtain ⟨v, hv⟩ := Stacks.StalkwiseGeneration.exists_mem_nvOpen_of_span_eq_top
    (Stacks.Ample.tensorPowModule X L (M : ℤ))
    (fun v : Stacks.SectionsVanishingOnSubscheme.vanishingSections k f W L (M : ℤ) =>
      ((v : Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L (M : ℤ))) :
        Γ(Stacks.Ample.tensorPowModule X L (M : ℤ), ⊤))) x (hgen x hx)
  refine ⟨(v : Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L (M : ℤ))), v.2, ?_⟩
  have hnv : x ∈ Stacks.Ample.nonvanishingLocus (Stacks.Ample.tensorPowModule X L (M : ℤ))
      ((v : Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L (M : ℤ))) :
        Γ(Stacks.Ample.tensorPowModule X L (M : ℤ), ⊤)) :=
    fun hm => ((Stacks.Chow.BertiniChain.notMem_nvOpen_iff _ _ x).2 hm) hv
  show x ∉ KLOS.Bertini.zeroLocus (Stacks.Ample.tensorPowModule X L (M : ℤ))
    ((v : Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L (M : ℤ))) :
        Γ(Stacks.Ample.tensorPowModule X L (M : ℤ), ⊤))
  exact fun hz => ((Set.ext_iff.1 (KLOS.Link.Lift.compl_nonvanishingLocus_eq
    (Stacks.Ample.tensorPowModule X L (M : ℤ)) _) x).2 hz) hnv

/-- Transport of `exists_vanishing_generated_pow` to `Nt L M` along the comparison isomorphism. -/
theorem exists_vanishing_generated (hLa : Scheme.Modules.IsAmple X L) (W : X.IdealSheafData) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x : X, x ∉ (W.support : Set X) →
      ∃ s ∈ Vvan f W (Nt L M), x ∉ KLOS.Bertini.zeroLocus (Nt L M) s := by
  haveI : Stacks.Ample.IsInvertibleModule X L := inferInstance
  have hA : Stacks.Ample.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hLa
  obtain ⟨M₀, hM₀⟩ := exists_vanishing_generated_pow (f := f) L hA W
  refine ⟨M₀, fun M hM x hx => ?_⟩
  obtain ⟨v, hvW, hvx⟩ := hM₀ M hM x hx
  haveI : Stacks.Ample.IsInvertibleModule X (Stacks.Ample.tensorPowModule X L (M : ℤ)) :=
    inferInstance
  let e : Nt L M ≅ Stacks.Ample.tensorPowModule X L (M : ℤ) :=
    Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X L (M : ℤ)
  let v' : Γ(Stacks.Ample.tensorPowModule X L (M : ℤ), ⊤) :=
    ((v : Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L (M : ℤ))) :
        Γ(Stacks.Ample.tensorPowModule X L (M : ℤ), ⊤))
  let s : Stacks.Bertini.globalSections k f (Nt L M) :=
    (Scheme.Modules.Hom.app e.symm.hom ⊤) v'
  refine ⟨s, ?_, ?_⟩
  · show pullbackGlobalSections W.subschemeι (Nt L M) s = 0
    exact (Stacks.Divisors.pullbackGlobalSections_iso_eq_zero_iff W.subschemeι e.symm v').2
      ((Stacks.SectionsVanishingOnSubscheme.mem_vanishingSections_iff k f W L (M : ℤ) _).1 hvW)
  · have hZ : zeroSchemeOfSection X (Nt L M) s =
        zeroSchemeOfSection X (Stacks.Ample.tensorPowModule X L (M : ℤ)) v' :=
      (zeroScheme_eq_of_iso e.symm rfl).symm
    show x ∉ (zeroSchemeOfSection X (Nt L M) s).support
    rw [hZ]
    exact hvx

end External

end KLOS.GProofs.IrredLift

end
