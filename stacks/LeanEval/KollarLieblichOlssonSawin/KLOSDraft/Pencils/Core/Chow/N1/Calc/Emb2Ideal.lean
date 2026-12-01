module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Emb2
public import StacksFrontier.AlgebraicGeometry.CommonDegreeTwist.AffineSectionBasis
public import StacksFrontier.AlgebraicGeometry.TwistPullbackRatio.Comparison
public import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
public import StacksFrontier.AlgebraicGeometry.EnriquesSeveriZariski.SectionSelection
public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpectrum.NoetherianModelClauses

set_option maxSynthPendingDepth 3

/-!
# Vanishing of a form at a point of `ℙ^m_k`, via the twisting sheaf

For a homogeneous `a` of degree `n` and a point `x` of `ℙ^m_k = Proj 𝒮`, the germ of the section
`degreeSection a` of `𝒪(n)` lies in `𝔪_x 𝒪(n)_x` iff `a ∈ x` (Stacks 01MV), and on an integral
closed subscheme with generic point over `x`, the pulled-back section vanishes iff this holds.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u

namespace KLOS.Chow.N1.Calc.Emb2

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {k : Type u} [Field k] {m : ℕ}

theorem whereInvertible_homogeneousSubmodule_eq_top :
    Stacks.AlgebraicGeometry.ProjInvertibleLocus.whereInvertible
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) 1 = ⊤ :=
  (Stacks.AlgebraicGeometry.GoodOpenClose.whereInvertible_eq_ratioLocus
    (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) 1).trans
    (Stacks.AlgebraicGeometry.ProjShared.ratioLocus_eq_top_of_adjoin_degree_one
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)
      (Stacks.AlgebraicGeometry.TwistFlatness.adjoin_degree_one_homogeneousSubmodule
        (Fin (m + 1)) k) 1)

/-- `a ∈ x` iff `x` lies outside the nonvanishing locus of the section `degreeSection a`. -/
theorem mem_iff_notMem_nonvanishingLocus (n : ℕ)
    (a : (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) n) (x : PS m k) :
    (a : MvPolynomial (Fin (m + 1)) k) ∈ x.asHomogeneousIdeal.toIdeal ↔
      x ∉ Stacks.Ample.nonvanishingLocus (X := PS m k)
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (n : ℤ))
        (degreeSection (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) n a) := by
  have key : ∀ N : ℕ, N = n * 1 → ∀ f : (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) N,
      x ∈ Stacks.Ample.nonvanishingLocus (X := PS m k)
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (N : ℤ))
        (degreeSection (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) N f) ↔
      x ∈ AlgebraicGeometry.Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)
        (f : MvPolynomial (Fin (m + 1)) k) := by
    rintro N rfl f
    exact Stacks.AlgebraicGeometry.CommonDegreeTwist.mem_nonvanishingLocus_degreeSection_iff'
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) 1 n f
      (by rw [whereInvertible_homogeneousSubmodule_eq_top]; trivial)
  rw [key n (by simp) a, AlgebraicGeometry.Proj.mem_basicOpen]
  tauto

variable {X : Scheme.{u}}

/-- On an integral locally Noetherian closed subscheme with invertible pulled-back module, the
pulled-back section vanishes iff the section vanishes at the image of the generic point. -/
theorem pullbackGlobalSections_eq_zero_iff_notMem {Y Z : Scheme.{u}} [IsIntegral Z]
    [IsLocallyNoetherian Z] (i : Z ⟶ Y) [IsClosedImmersion i] (M : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Z ((Scheme.Modules.pullback i).obj M)] (s : Γ(M, ⊤)) :
    pullbackGlobalSections i M s = 0 ↔
      i.base (genericPoint (Z : Type u)) ∉ Stacks.Ample.nonvanishingLocus M s := by
  have hpre := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections
    i M s
  constructor
  · intro h hmem
    have h2 := (Set.ext_iff.mp hpre _).mp hmem
    rw [h] at h2
    simp [Stacks.Ample.nonvanishingLocus] at h2
  · intro hnot
    have hs : (M.presheaf.Γgerm (i.base (genericPoint (Z : Type u)))).hom s ∈
        Stacks.ModuleStalk.maximalSmul M (i.base (genericPoint (Z : Type u))) := by
      simpa [Stacks.Ample.nonvanishingLocus] using hnot
    rw [Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection]
    exact Stacks.EnriquesSeveriZariski.pullbackGlobalSection_eq_zero_of_mem_maximalSmul
      i M rfl s hs

/-- The closed immersion `closure {z} ↪ X ↪ ℙ^m_k`. -/
abbrev jz' (ι : X ⟶ PS m k) (z : X) : (Stacks.Chow.integralComponentAt z).subscheme ⟶ PS m k :=
  (Stacks.Chow.integralComponentAt z).subschemeι ≫ ι

/-- A form of degree `n` lies in the prime of `ι z` iff the section of `𝒪(n)` it defines pulls back
to zero on `closure {z}`. -/
theorem pullback_degreeSection_eq_zero_iff (ι : X ⟶ PS m k) [IsClosedImmersion ι] (z : X) (n : ℕ)
    (a : (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) n) :
    pullbackGlobalSections (jz' ι z)
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (n : ℤ))
        (degreeSection (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) n a) = 0 ↔
      (a : MvPolynomial (Fin (m + 1)) k) ∈ (ι.base z).asHomogeneousIdeal.toIdeal := by
  have : IsIntegral (Stacks.Chow.integralComponentAt z).subscheme :=
    Stacks.Chow.isIntegral_integralComponentAt z
  have : IsLocallyNoetherian (PS m k) :=
    Stacks.AlgebraicGeometry.Proj.isLocallyNoetherian_proj _
  have : IsLocallyNoetherian (Stacks.Chow.integralComponentAt z).subscheme :=
    isLocallyNoetherian_of_isImmersion (jz' ι z)
  have hgen : (jz' ι z).base (genericPoint (Stacks.Chow.integralComponentAt z).subscheme) =
      ι.base z := congrArg ι.base (Stacks.Chow.genericPointOf_integralComponentAt z)
  have hinv : Stacks.Ample.IsInvertibleModule (PS m k)
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (n : ℤ)) :=
    Stacks.PicardUFD.isInvertible_twistingSheaf k m n
  have hinv' := Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback (jz' ι z)
    (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (n : ℤ) :
      (PS m k).Modules)
  rw [mem_iff_notMem_nonvanishingLocus n a, ← hgen]
  exact pullbackGlobalSections_eq_zero_iff_notMem (jz' ι z) _ _

end KLOS.Chow.N1.Calc.Emb2

end
