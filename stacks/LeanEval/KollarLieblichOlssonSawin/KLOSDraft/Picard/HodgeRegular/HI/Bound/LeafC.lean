module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.Leaves

set_option maxSynthPendingDepth 3

/-!
# Leaf (c): a nonzero section of `M` forces `(A·M) ≥ 0` for ample `A`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Opposite

universe u

namespace KLOS.HI

attribute [local instance] AlgebraicGeometry.isInvertible_update

variable {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k))

theorem intersect2_nonneg_of_section [IsProper g] [IsIntegral Y]
    (hdim : topologicalKrullDim Y = 2) (A M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]
    (hA : Scheme.Modules.IsAmple Y A)
    (s : Γ(M, ⊤)) (hs : s ≠ 0) : 0 ≤ intersect2 g hdim.le A M := by
  let t : M.sections := M.val.sectionsMk
    (fun U => M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s) (by
      intro U V f
      show M.presheaf.map f (M.presheaf.map (homOfLE le_top).op s) =
        M.presheaf.map (homOfLE le_top).op s
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl)
  have heval : t.eval (op ⊤) = s := by
    show M.presheaf.map (𝟙 (op ⊤)) s = s
    simp
  have ht : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t :=
    isRegularSection_of_eval_top_ne_zero M t (by rwa [heval])
  have hC : Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme Y M (t.eval (op ⊤))) :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Y M t).mpr ht
  set Dv := zeroScheme Y M (t.eval (op ⊤)) with hDv
  haveI : Stacks.Divisors.IsEffectiveCartierDivisor Dv := hC
  have e : M ≅ Stacks.Divisors.invertibleSheaf' Dv :=
    invertibleSheafIsoZeroSchemeOfIsRegularSection M t ht
  have hL : (Scheme.Modules.pullback (𝟙 Y)).obj M ≅ (Stacks.Divisors.invertibleSheaf Dv : Y.Modules) :=
    (Scheme.Modules.pullbackId Y).app M ≪≫ e
  have hd2 : topologicalKrullDim Y ≤ ((1 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hdim]; norm_num
  have hle := topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k g (𝟙 Y) 1
    hd2 Dv
  haveI iMA : ∀ j : Fin 2, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (![M, A] j) :=
    fun j => by fin_cases j <;> assumption
  have k1 := intersectionNumber_eq_of_isEffectiveCartierDivisor' k g (𝟙 Y) 1 hd2 ![M, A] Dv hL
  have r1 : intersect2 g hdim.le M A = intersectionNumber k g (𝟙 Y) (1 + 1) hd2 ![M, A] := rfl
  rw [intersect2_comm, r1, k1]
  rcases hle.lt_or_eq with hlt | heq
  · rw [intersectionNumber_eq_zero_of_topologicalKrullDim_lt k g _ 1 _ hlt _]
  · exact (intersectionNumber_pos k g (Dv.subschemeι ≫ 𝟙 Y) 1 (by exact_mod_cast heq)
      (fun t : Fin 1 => ![M, A] t.succ) (fun t => by fin_cases t; exact hA)).le

theorem intersect2_nonneg_of_h0_pos_proved [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y = 2) (A M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]
    (hA : Scheme.Modules.IsAmple Y A) (hsec : 0 < hh g M 0) :
    0 ≤ intersect2 g hdim.le A M := by
  have : Nontrivial (cohomologyOverField k g M 0) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : Module.finrank k (cohomologyOverField k g M 0) = 0 := Module.finrank_zero_of_subsingleton
    exact absurd hsec (by unfold hh; omega)
  obtain ⟨a, ha⟩ := exists_ne (0 : cohomologyOverField k g M 0)
  refine intersect2_nonneg_of_section g hdim A M hA
    ((cohomologyOverFieldZeroIsoSections k g M).hom a) fun h0 => ha ?_
  have h1 := (ConcreteCategory.injective_of_mono_of_preservesPullback
    (cohomologyOverFieldZeroIsoSections k g M).hom)
  exact h1 (h0.trans ((cohomologyOverFieldZeroIsoSections k g M).hom.hom.map_zero).symm)

end KLOS.HI

end
