module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ComponentsVanishing
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf

set_option maxSynthPendingDepth 3

/-!
# A nonzero section of `M` with `(A·M) = 0` forces `(M·M) = 0` (leaf (3) of cluster `HI`)

`Z = Z(s)` is an effective Cartier divisor with `𝒪(Z) ≅ M`; by Tag 0BEU
`(A·M) = (A · Z)` and `(M·M) = (M · Z)`. As `dim Z ≤ 1`: if `dim Z = 1` then `(A·Z) > 0` (Tag 0BEV),
else `(M · Z) = 0` (Tag 0BES).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Opposite

universe u

namespace KLOS.HI

attribute [local instance] AlgebraicGeometry.isInvertible_update

variable {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k))

theorem intersect2_self_eq_zero_of_section [IsProper g] [IsIntegral Y]
    (hdim : topologicalKrullDim Y = 2) (A M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]
    (hA : Scheme.Modules.IsAmple Y A) (hAM : intersect2 g hdim.le A M = 0)
    (s : Γ(M, ⊤)) (hs : s ≠ 0) : intersect2 g hdim.le M M = 0 := by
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
  have hMA : intersect2 g hdim.le M A = 0 := by rw [intersect2_comm]; exact hAM
  haveI iMA : ∀ j : Fin 2, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (![M, A] j) :=
    fun j => by fin_cases j <;> assumption
  haveI iMM : ∀ j : Fin 2, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (![M, M] j) :=
    fun j => by fin_cases j <;> assumption
  have k1 := intersectionNumber_eq_of_isEffectiveCartierDivisor' k g (𝟙 Y) 1 hd2 ![M, A] Dv hL
  have k2 := intersectionNumber_eq_of_isEffectiveCartierDivisor' k g (𝟙 Y) 1 hd2 ![M, M] Dv hL
  have r1 : intersect2 g hdim.le M A = intersectionNumber k g (𝟙 Y) (1 + 1) hd2 ![M, A] := rfl
  have r2 : intersect2 g hdim.le M M = intersectionNumber k g (𝟙 Y) (1 + 1) hd2 ![M, M] := rfl
  rw [r1, k1] at hMA
  rw [r2, k2]
  rcases hle.lt_or_eq with hlt | heq
  · exact intersectionNumber_eq_zero_of_topologicalKrullDim_lt k g _ 1 _ hlt _
  · exfalso
    have hpos := intersectionNumber_pos k g (Dv.subschemeι ≫ 𝟙 Y) 1 (by exact_mod_cast heq)
      (fun t : Fin 1 => ![M, A] t.succ) (fun t => by fin_cases t; exact hA)
    exact absurd hMA hpos.ne'

end KLOS.HI

end
