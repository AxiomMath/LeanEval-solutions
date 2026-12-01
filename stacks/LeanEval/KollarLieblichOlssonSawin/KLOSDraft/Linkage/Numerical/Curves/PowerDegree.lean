module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegreeTwist
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Sum
public import Mathlib.AlgebraicGeometry.Limits
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PowerDegree.Add

set_option maxSynthPendingDepth 3

/-!
# The length of `m D` on a proper curve

For an effective Cartier divisor `D` on a proper curve `Y` over `k`, `dim_k Γ(m D, 𝒪_{mD}) =
m · dim_k Γ(D, 𝒪_D)` (here `m D` is the closed subscheme with ideal sheaf `ℐ_D ^ m`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [IsProper g]

/-- `Γ(D, 𝒪_D)` as a `k`-algebra, for `D` a closed subscheme of `Y`. -/
@[instance_reducible]
def idealSubschemeAlgebra (D : Y.IdealSheafData) : Algebra k Γ(D.subscheme, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ g).appTop).hom.toAlgebra

/-- `D ^ (j + 1)` is an effective Cartier divisor with `deg 𝒪(D ^ (j + 1)) = (j + 1) deg 𝒪(D)`. -/
theorem isEffectiveCartierDivisor_pow_succ_and_degree (hdim : topologicalKrullDim Y ≤ 1)
    (D : Y.IdealSheafData) [hD : Stacks.Divisors.IsEffectiveCartierDivisor D] (j : ℕ) :
    ∃ h : Stacks.Divisors.IsEffectiveCartierDivisor (D ^ (j + 1)),
      invertibleCurveDegree k g hdim (Stacks.Divisors.modulesInvertibleSheaf (D ^ (j + 1))) =
        (j + 1) * invertibleCurveDegree k g hdim (Stacks.Divisors.modulesInvertibleSheaf D) := by
  induction j with
  | zero =>
    refine ⟨by simpa using hD, ?_⟩
    simp
  | succ j ih =>
    obtain ⟨h, hdeg⟩ := ih
    have h' : Stacks.Divisors.IsEffectiveCartierDivisor (D ^ (j + 1) * D) :=
      isEffectiveCartierDivisor_mul _ _ h hD
    rw [pow_succ D (j + 1)]
    refine ⟨h', ?_⟩
    rw [invertibleCurveDegree_mul g hdim, hdeg]
    push_cast
    ring

theorem finrank_globalSections_pow (hdim : topologicalKrullDim Y ≤ 1) (D : Y.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor D] (m : ℕ)
    [Stacks.Divisors.IsEffectiveCartierDivisor (D ^ m)] :
    letI := idealSubschemeAlgebra g D
    letI := idealSubschemeAlgebra g (D ^ m)
    Module.finrank k Γ((D ^ m).subscheme, ⊤) = m * Module.finrank k Γ(D.subscheme, ⊤) := by
  letI := idealSubschemeAlgebra g D
  letI := idealSubschemeAlgebra g (D ^ m)
  cases m with
  | zero =>
    have : IsEmpty (D ^ 0).subscheme := by
      rw [pow_zero]; exact inferInstanceAs (IsEmpty (⊤ : Y.IdealSheafData).subscheme)
    have hU : (⊤ : (D ^ 0).subscheme.Opens) = ⊥ := by
      refine TopologicalSpace.Opens.ext ?_
      ext x; exact (IsEmpty.false x).elim
    have : Subsingleton Γ((D ^ 0).subscheme, ⊤) := by
      rw [hU]; infer_instance
    simpa using Module.finrank_zero_of_subsingleton (R := k) (M := Γ((D ^ 0).subscheme, ⊤))
  | succ j =>
    obtain ⟨h, hdeg⟩ := isEffectiveCartierDivisor_pow_succ_and_degree g hdim D j
    have h1 := invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections k g hdim (D ^ (j + 1))
    have h2 := invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections k g hdim D
    rw [h1, h2] at hdeg
    exact_mod_cast hdeg

end KLOS

end
