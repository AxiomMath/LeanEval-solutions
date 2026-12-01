module

public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequence
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.ContainedSubscheme
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback

set_option maxSynthPendingDepth 3

/-!
# General sheaf-theoretic lemmas for the Koszul argument (KLOS 3.3.12 (3))

* `exists_eq_smul_of_zeroScheme_le` : if `s` is a regular section of an invertible module and `t`
  vanishes on the zero scheme `Z(s)` (i.e. `Z(t) ⊇ Z(s)`, in terms of ideal sheaves
  `I(Z(t)) ≤ I(Z(s))`), then `t = w • s` for a global function `w`.  (Left exactness of `Γ` on
  `0 → 𝒪 → L → i_* i^* L → 0`, `AlgebraicGeometry.shortExact_zeroScheme_of_isRegularSection`.)
* `le_of_support_subset_of_isReduced` : if `J` cuts out a reduced subscheme, an ideal sheaf `I`
  whose zero locus contains that of `J` is contained in `J`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace KLOS

/-- Evaluating an exact sequence `0 → ℱ → ℱ' → ℱ''` of modules on a scheme at an open `U` gives
an exact sequence of sections over `U` (copied from the private
`AlgebraicGeometry.sections_exact` in `StacksDraft/AlgebraicGeometry/Divisors/Reflexive/ExactSequence.lean`). -/
theorem sections_exact {X : Scheme.{u}} {U : X.Opens} {F F' F'' : X.Modules}
    (f : F ⟶ F') (g : F' ⟶ F'') [Mono f] (hfg : f ≫ g = 0)
    (hexact : (ShortComplex.mk f g hfg).Exact) :
    Function.Exact (fun s : Γ(F, U) => (f.app U) s) (fun s : Γ(F', U) => (g.app U) s) := by
  let T := Scheme.Modules.toPresheaf X
  let E := (evaluation X.Opensᵒᵖ Ab.{u}).obj (Opposite.op U)
  have : E.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have : PreservesFiniteLimits E := inferInstance
  have hfgE : E.map (T.map f) ≫ E.map (T.map g) = 0 := by
    rw [← E.map_comp, ← T.map_comp, hfg]
    simp
  exact (ShortComplex.ab_exact_iff_function_exact (.mk _ _ hfgE)).mp
    (ShortComplex.exact_of_f_is_kernel _
      (KernelFork.mapIsLimit _ (KernelFork.mapIsLimit _ hexact.fIsKernel T) E))

/-- Kernel lemma: a section vanishing on the zero scheme of a regular section is a multiple of it. -/
theorem exists_eq_smul_of_zeroScheme_le {X : Scheme.{u}} (M : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] (s t : Γ(M, ⊤))
    (hs : Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme X M s))
    (h : zeroScheme X M t ≤ zeroScheme X M s) : ∃ w : Γ(X, ⊤), t = w • s := by
  obtain ⟨sS, rfl⟩ : ∃ sS : M.sections, sS.eval (op ⊤) = s :=
    ⟨Stacks.Divisors.sectionsOfTop M s, by
      rw [Stacks.Divisors.sectionsOfTop_eval]
      exact congrArg (fun j => M.presheaf.map j s) (Subsingleton.elim _ (𝟙 _)) |>.trans
        (by rw [M.presheaf.map_id]; rfl)⟩
  have hreg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property sS :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X M sS).1 hs
  obtain ⟨hfg, hS⟩ := shortExact_zeroScheme_of_isRegularSection X M sS hreg
  set i := (zeroScheme X M (sS.eval (op ⊤))).subschemeι with hi
  set g := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M with hg
  set f := M.unitHomEquiv.symm sS with hf
  have := hS.mono_f
  have hexact := sections_exact (U := ⊤) f g hfg hS.exact
  have hgt : g.app ⊤ t = 0 := by
    have hp : pullbackGlobalSections i M t = 0 :=
      Stacks.Divisors.pullbackGlobalSections_subschemeι_eq_zero_of_le M t _ h
    have he : i ⁻¹ᵁ (⊤ : X.Opens) = ⊤ := by ext x; simp
    let p := ((Scheme.Modules.pullback i).obj M).presheaf.map (eqToHom he).op
    have hpIso : IsIso p := inferInstanceAs (IsIso
      (((Scheme.Modules.pullback i).obj M).presheaf.mapIso (eqToIso he).op).hom)
    have hp' : ConcreteCategory.hom p (g.app ⊤ t) = 0 := hp
    exact (ConcreteCategory.bijective_of_isIso p).1 (hp'.trans (map_zero _).symm)
  obtain ⟨w, hw⟩ := (hexact t).1 hgt
  refine ⟨w, ?_⟩
  rw [← hw]
  refine (Scheme.Modules.unitHomEquiv_symm_app_apply M sS ⊤ w).trans ?_
  congr 1
  exact (congrArg (fun j => M.presheaf.map j (sS.eval (op ⊤))) (Subsingleton.elim _ (𝟙 _))).trans
    (by rw [M.presheaf.map_id]; rfl)

/-- On a reduced closed subscheme, vanishing at all points is vanishing scheme-theoretically. -/
theorem le_of_support_subset_of_isReduced {X : Scheme.{u}} (I J : X.IdealSheafData)
    (hJ : IsReduced J.subscheme) (h : (J.support : Set X) ⊆ I.support) : I ≤ J := by
  calc I ≤ Scheme.IdealSheafData.vanishingIdeal I.support :=
        Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp le_rfl
    _ ≤ Scheme.IdealSheafData.vanishingIdeal J.support :=
        Scheme.IdealSheafData.vanishingIdeal_antimono (SetLike.coe_subset_coe.mp h)
    _ = J := (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme J _ rfl).symm

end KLOS

end
