module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.DimDrop.Nonvanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Conn.Core
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeEffectiveCartierDivisorDimension
public import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.FlatPullbackVariety

set_option maxSynthPendingDepth 3

/-!
# Cutting an integral proper scheme by a section of an ample sheaf
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits Stacks.Chow Opposite

universe u

namespace KLOS.Bertini.Conn

theorem dim_le_dim_zeroScheme_add_one {K : Type u} [Field K] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (.of K)) [IsProper f]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (hL : Scheme.Modules.IsAmple X L) (s : Γ(L, ⊤)) (hpos : ¬ topologicalKrullDim X ≤ 0) :
    topologicalKrullDim X ≤ topologicalKrullDim (zeroSchemeOfSection X L s).subscheme + 1 := by
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    ‹Stacks.Ample.IsInvertibleModule X L›
  by_cases hs : s = 0
  · have hbot : zeroSchemeOfSection X L s = ⊥ := by
      subst hs
      exact Stacks.Divisors.zeroScheme_zero_eq_bot L
    rw [hbot]
    have : IsIso (⊥ : X.IdealSheafData).subschemeι := inferInstance
    rw [(asIso (⊥ : X.IdealSheafData).subschemeι).schemeIsoToHomeo.isHomeomorph.topologicalKrullDim_eq]
    exact le_add_of_nonneg_right zero_le_one
  · have hne : Nonempty (zeroSchemeOfSection X L s).subscheme := by
      by_contra hcon
      exact hpos (topologicalKrullDim_le_zero_of_zeroScheme_isEmpty f L hL s
        (not_nonempty_iff.1 hcon))
    let t : L.sections := L.val.sectionsMk
      (fun U => L.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s) (by
        intro U V f
        show L.presheaf.map f (L.presheaf.map (homOfLE le_top).op s) =
          L.presheaf.map (homOfLE le_top).op s
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl)
    have heval : t.eval (op ⊤) = s := by
      show L.presheaf.map (𝟙 (op ⊤)) s = s
      simp
    have hreg := AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero L t (by rwa [heval])
    have hcart : Stacks.Divisors.IsEffectiveCartierDivisor (Stacks.Divisors.zeroScheme X L s) := by
      rw [← heval]
      exact (AlgebraicGeometry.isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L t).2 hreg
    have : IsVariety K f := { }
    obtain ⟨n, hn⟩ := exists_topologicalKrullDim_eq_natCast_of_isVariety K f
    have : JacobsonSpace (Stacks.Chow.fieldChowSituation K).S :=
      inferInstanceAs (JacobsonSpace (Spec (.of K)))
    have hequi : TopologicalSpace.Equidimensional X := by
      intro V hV W hW
      rw [irreducibleComponents_eq_singleton] at hV hW
      rw [Set.mem_singleton_iff.1 hV, Set.mem_singleton_iff.1 hW]
    have hdrop := Stacks.Chow.topologicalKrullDim_irreducibleComponents_of_isEffectiveCartierDivisor
      (Stacks.Chow.fieldChowSituation K)
      (fun t _ ↦ Stacks.Chow.fieldChowSituation_dimensionFunction K t) f n hequi hn
      (Stacks.Divisors.zeroScheme X L s) hcart hne
    rw [zeroSchemeOfSection_eq_zeroScheme, hdrop.2, hn]
    norm_cast
    omega

end KLOS.Bertini.Conn
