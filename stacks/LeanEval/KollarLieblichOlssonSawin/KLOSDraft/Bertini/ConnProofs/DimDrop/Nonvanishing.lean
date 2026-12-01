module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.Restrict
public import StacksFrontier.AlgebraicGeometry.AmpleCurve.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleAffineAvoidance.AmpleFiniteSet
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzCone.ZeroSchemeChart
public import StacksFrontier.AlgebraicGeometry.Perfect.C1590Private.NonvanishingGeneration

set_option maxSynthPendingDepth 3

/-!
# An ample line bundle with a nowhere vanishing section on a proper integral scheme
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits Stacks.Chow

universe u

namespace KLOS.Bertini.Conn

/-- If `X` is integral and proper over a field, `L` is ample and invertible, and `s ∈ Γ(L, ⊤)` has
empty zero scheme, then `dim X ≤ 0`.  (Idea: `Γ(X,𝒪)` is a field, `s^n` trivializes `L^n`, so an
affine `X_t` with `t ∈ Γ(L^n)` is `X_f` for a global function `f`, which is `0` or a unit;
hence `X` is affine, hence of dimension `0`.) -/
theorem topologicalKrullDim_le_zero_of_zeroScheme_isEmpty {K : Type u} [Field K] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (.of K)) [IsProper f]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (hL : Scheme.Modules.IsAmple X L) (s : Γ(L, ⊤))
    (h : IsEmpty (zeroSchemeOfSection X L s).subscheme) :
    topologicalKrullDim X ≤ 0 := by
  classical
  have hF : IsField Γ(X, ⊤) := isField_of_universallyClosed K f
  set a := Stacks.LefschetzCone.degreeOneSection L s with ha
  have hnv : Stacks.AmpleFiniteAvoidance.nvOpen L a = ⊤ := by
    refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x => ?_)
    rw [Stacks.AmpleFiniteAvoidance.coe_nvOpen]
    show x ∈ Stacks.Ample.nonvanishingLocus _ _
    rw [Stacks.LefschetzCone.globalSection_degreeOneSection]
    have := AlgebraicGeometry.C1590Private.mem_nonvanishingLocus_iso_iff
      (Stacks.AmpleNonvanishingUniversallyClosed.oneIso L).symm s x
    refine this.mpr ?_
    rw [AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme]
    intro hx
    have hx' : x ∈ Set.range (zeroSchemeOfSection X L s).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hx
    obtain ⟨y, -⟩ := hx'
    exact h.false y
  have hqa := Stacks.AmpleAffineAvoidance.isQuasiAffine_nvOpen L
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).mp hL) le_rfl a
  rw [hnv] at hqa
  have hF' : IsField Γ((⊤ : X.Opens).toScheme, ⊤) :=
    (MulEquiv.isField hF (⊤ : X.Opens).topIso.commRingCatIsoToRingEquiv.toMulEquiv)
  have hemb := hqa.isEmbedding
  haveI : Subsingleton (Spec Γ((⊤ : X.Opens).toScheme, ⊤)) := by
    letI := hF'.toField
    refine ⟨fun p q => PrimeSpectrum.ext ?_⟩
    rw [Ideal.eq_bot_of_prime p.asIdeal, Ideal.eq_bot_of_prime q.asIdeal]
  have h1 : Subsingleton ((⊤ : X.Opens).toScheme) := hemb.injective.subsingleton
  have h2 : Subsingleton X := by
    refine Function.Surjective.subsingleton (f := (⊤ : X.Opens).ι) ?_
    intro x
    have : x ∈ Set.range (⊤ : X.Opens).ι := by rw [Scheme.Opens.range_ι]; trivial
    exact this
  haveI : DiscreteTopology X := Subsingleton.discreteTopology
  exact topologicalKrullDim_zero_of_discreteTopology X

end KLOS.Bertini.Conn
