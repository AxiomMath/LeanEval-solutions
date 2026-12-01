module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.Leaves
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ClosedImmersionTransport

set_option maxSynthPendingDepth 3

/-!
# Leaf (e): the degree of `M|_{Z(s)}` is `(P·M)`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Opposite

universe u

namespace KLOS.HI

attribute [local instance] AlgebraicGeometry.isInvertible_update

variable {k : Type u} [Field k] {Y : Scheme.{u}} {g : Y ⟶ Spec (.of k)}

theorem intersectionNumber_comp_id' {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (i : Z ⟶ X) [IsClosedImmersion i] (d : ℕ) (hd : topologicalKrullDim Z ≤ (d : WithBot ℕ∞))
    (L : Fin d → X.Modules) [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)] :
    intersectionNumber k f (i ≫ 𝟙 X) d hd L = intersectionNumber k f i d hd L :=
  intersectionNumber_congr_immersion k f (Category.comp_id i) d hd L

theorem intersection_pullback_closedImm {X C : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (j : C ⟶ X) [IsClosedImmersion j] [IsIntegral C] (I : X.IdealSheafData) (hI : j.ker = I)
    (hC : topologicalKrullDim C = ((1 : ℕ) : WithBot ℕ∞))
    (hI1 : topologicalKrullDim I.subscheme ≤ ((1 : ℕ) : WithBot ℕ∞)) (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    intersectionNumber k (j ≫ f) (𝟙 C) 1 hC.le (fun _ => (Scheme.Modules.pullback j).obj M) =
      intersectionNumber k f I.subschemeι 1 hI1 (fun _ => M) := by
  subst hI
  exact intersectionNumber_subschemeι_ker_eq k f j 1 hC hI1 (fun _ => M)

theorem deg_aux_gen [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y = 2) (P : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 P]
    (Dv : Y.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor Dv]
    [IsIntegral Dv.subscheme]
    (hL : (Scheme.Modules.pullback (𝟙 Y)).obj P ≅ (Stacks.Divisors.invertibleSheaf Dv : Y.Modules))
    (M : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] :
    ∃ (hd : topologicalKrullDim Dv.subscheme ≤ 1),
      intersectionNumber k (Dv.subschemeι ≫ g) (𝟙 _) 1 hd
        (fun _ => (Scheme.Modules.pullback Dv.subschemeι).obj M) = intersect2 g hdim.le P M := by
  have hd2 : topologicalKrullDim Y ≤ ((1 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hdim]; norm_num
  have hd1 := topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k g (𝟙 Y) 1
    hd2 Dv
  haveI iPM : ∀ j : Fin 2, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (![P, M] j) :=
    fun j => by fin_cases j <;> assumption
  have k1 := intersectionNumber_eq_of_isEffectiveCartierDivisor' k g (𝟙 Y) 1 hd2 ![P, M] Dv hL
  have r1 : intersect2 g hdim.le P M = intersectionNumber k g (𝟙 Y) (1 + 1) hd2 ![P, M] := rfl
  have hd1' : topologicalKrullDim Dv.subscheme ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    simpa using hd1
  refine ⟨hd1', ?_⟩
  have hfam : (fun t : Fin 1 => ![P, M] t.succ) = fun _ => M :=
    funext fun t => by fin_cases t; rfl
  rw [r1, k1, intersectionNumber_congr_family k g _ 1 _ hfam]
  rcases hd1'.lt_or_eq with hlt | heq
  · rw [intersectionNumber_eq_zero_of_topologicalKrullDim_lt k _ _ 1 _ hlt _,
      intersectionNumber_eq_zero_of_topologicalKrullDim_lt k g _ 1 _ hlt _]
  · rw [intersection_pullback_closedImm g Dv.subschemeι Dv (Scheme.IdealSheafData.ker_subschemeι Dv)
      heq hd1' M]
    exact (intersectionNumber_comp_id' g Dv.subschemeι 1 hd1' _).symm

theorem deg_restrict_aux [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y = 2) (P : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 P]
    (t : P.sections) (ht : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t)
    [IsIntegral (zeroSub P (t.eval (op ⊤)))] (M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] :
    ∃ (hd : topologicalKrullDim (zeroSub P (t.eval (op ⊤))) ≤ 1),
      intersectionNumber k (zeroι P (t.eval (op ⊤)) ≫ g) (𝟙 _) 1 hd
        (fun _ => (Scheme.Modules.pullback (zeroι P (t.eval (op ⊤)))).obj M) =
        intersect2 g hdim.le P M := by
  have hC : Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme Y P (t.eval (op ⊤))) :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Y P t).mpr ht
  haveI := hC
  have e : P ≅ Stacks.Divisors.invertibleSheaf' (zeroScheme Y P (t.eval (op ⊤))) :=
    invertibleSheafIsoZeroSchemeOfIsRegularSection P t ht
  have hL := (Scheme.Modules.pullbackId Y).app P ≪≫ e
  exact deg_aux_gen hdim P (zeroScheme Y P (t.eval (op ⊤))) hL M

theorem deg_restrict_eq_proved [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y = 2) (P : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 P]
    (s : Γ(P, ⊤)) (hs : s ≠ 0) [IsIntegral (zeroSub P s)] (M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] :
    ∃ (hd : topologicalKrullDim (zeroSub P s) ≤ 1),
      intersectionNumber k (zeroι P s ≫ g) (𝟙 _) 1 hd
        (fun _ => (Scheme.Modules.pullback (zeroι P s)).obj M) = intersect2 g hdim.le P M := by
  let t : P.sections := P.val.sectionsMk
    (fun U => P.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s) (by
      intro U V f
      show P.presheaf.map f (P.presheaf.map (homOfLE le_top).op s) =
        P.presheaf.map (homOfLE le_top).op s
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl)
  have heval : t.eval (op ⊤) = s := by
    show P.presheaf.map (𝟙 (op ⊤)) s = s
    simp
  have ht : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t :=
    isRegularSection_of_eval_top_ne_zero P t (by rwa [heval])
  have key : ∀ s' : Γ(P, ⊤), s' = t.eval (op ⊤) → ∀ [IsIntegral (zeroSub P s')],
      ∃ (hd : topologicalKrullDim (zeroSub P s') ≤ 1),
      intersectionNumber k (zeroι P s' ≫ g) (𝟙 _) 1 hd
        (fun _ => (Scheme.Modules.pullback (zeroι P s')).obj M) = intersect2 g hdim.le P M := by
    intro s' hs' _
    subst hs'
    exact deg_restrict_aux hdim P t ht M
  exact key s heval.symm

end KLOS.HI

end
