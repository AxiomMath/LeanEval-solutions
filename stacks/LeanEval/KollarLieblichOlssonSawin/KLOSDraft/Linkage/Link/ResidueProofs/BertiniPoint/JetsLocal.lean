module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesCotangentCut
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.IntersectionInvertibleSheaf
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic

set_option maxSynthPendingDepth 3

/-!
# Local coefficient of a section of an invertible module at a point

For an invertible module `M` there is a stalk basis `β` of `M_x` such that, whenever the germ of a
global section `s` is `a • β`, the stalk at `x` of the ideal of the zero scheme of `s` is `(a)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Link.Res.BP

theorem bpJet_local {X : Scheme.{u}} (M : X.Modules) [IsInvertibleModule X M] (x : X) :
    ∃ β : M.presheaf.stalk x, Stacks.Divisors.IsStalkBasis M x β ∧
      ∀ (s : Γ(M, ⊤)) (a : X.presheaf.stalk x), (M.presheaf.Γgerm x).hom s = a • β →
        IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X M s) x = Ideal.span {a} := by
  obtain ⟨U, hxU, e, hβ⟩ := Stacks.Chow.exists_affineOpen_linearEquiv_isStalkBasis M x
  refine ⟨_, hβ, fun s a ha => ?_⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, e (M.presheaf.map (homOfLE le_top).op s) = a₀ := ⟨_, rfl⟩
  have hres : M.presheaf.map (homOfLE (le_top : (U : X.Opens) ≤ ⊤)).op s = a₀ • e.symm 1 := by
    rw [← ha₀]
    conv_lhs => rw [← e.symm_apply_apply (M.presheaf.map (homOfLE le_top).op s)]
    simpa using e.symm.map_smul (e (M.presheaf.map (homOfLE le_top).op s)) (1 : Γ(X, U.1))
  have h2 : (M.presheaf.Γgerm x).hom s =
      (X.presheaf.germ U.1 x hxU).hom a₀ • M.presheaf.germ U.1 x hxU (e.symm 1) := by
    rw [← TopCat.Presheaf.Γgerm_res_apply (i := homOfLE (le_top : (U : X.Opens) ≤ ⊤))
      M.presheaf x hxU s, hres]
    exact Stacks.ModuleStalk.germ_smul M x U.1 hxU _ _
  have h3 : a = (X.presheaf.germ U.1 x hxU).hom a₀ := hβ.1 (ha.symm.trans h2)
  rw [h3, Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme]
  exact Stacks.Divisors.stalk_zeroScheme_eq_span_germ M s U e a₀ ha₀ x hxU

end KLOS.Link.Res.BP

end
