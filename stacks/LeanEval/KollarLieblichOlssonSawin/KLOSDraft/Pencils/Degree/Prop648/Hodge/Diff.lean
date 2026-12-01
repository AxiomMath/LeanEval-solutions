module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection.TensorPowerClass
public import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Additivity

set_option maxSynthPendingDepth 3

/-!
# Hodge leaf: additivity of curve degrees (`exists_diff`)

`M = L^{⊗a} ⊗ (L'^{⊗b})^{⊗ -1}`; `N ⊗ M ≅ L^{⊗a}` (`tensorInverseIso`) and
`intersectionNumber_tensor` give `deg L^a = deg N + deg M`.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Hodge

open Stacks.SheafOfModules.Invertible (tensorPowerModule)

attribute [local instance] schemeModulesMonoidal

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]


/-- Copy of `dim_integralComponentAt` (`Picard/HodgeBasics/Curves.lean`),
reproved here because importing that file pulls in a StacksDraft instance
(`Stacks.Models.RegularModelSituation.*`) that makes `DiscreteTopology X` searches time out. -/
theorem dim_integralComponentAt {A : Scheme.{u}} (x : A) :
    topologicalKrullDim (Stacks.Chow.integralComponentAt x).subscheme =
      (Order.height x : WithBot ℕ∞) := by
  have hrange : Set.range (Stacks.Chow.integralComponentAt x).subschemeι.base =
      closure ({x} : Set A) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt]
  rw [← topologicalKrullDim_closure_singleton_eq_height]
  calc topologicalKrullDim (Stacks.Chow.integralComponentAt x).subscheme
      = topologicalKrullDim (Set.univ : Set (Stacks.Chow.integralComponentAt x).subscheme) :=
        (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph).symm
    _ = topologicalKrullDim (Set.range (Stacks.Chow.integralComponentAt x).subschemeι.base) := by
        rw [← Set.image_univ]
        exact ((Stacks.Chow.integralComponentAt x).subschemeι.isClosedEmbedding.homeomorphImage
          Set.univ).isHomeomorph.topologicalKrullDim_eq
    _ = topologicalKrullDim (closure ({x} : Set A)) := by rw [hrange]

theorem cycleDegree_eq_inum {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsProper f]
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (x : X) (d : ℕ) (hd : (height x).toNat = d)
    (hdim : topologicalKrullDim (Stacks.Chow.integralComponentAt x).subscheme ≤ d) :
    cycleDegree k f L x =
      intersectionNumber k f (Stacks.Chow.integralComponentAt x).subschemeι d hdim (fun _ => L) := by
  subst hd
  simp [cycleDegree, hdim]

theorem exists_diff_proof (a b : ℕ) (L L' : Inv X) :
    ∃ M : Inv X, ∀ c : X, height c = 1 →
      cdeg f M c = (a : ℤ) * cdeg f L c - b * cdeg f L' c := by
  haveI hL := L.2
  haveI hL' := L'.2
  let P : X.Modules := tensorPowerModule L.1 (a : ℤ)
  let N : X.Modules := tensorPowerModule L'.1 (b : ℤ)
  haveI hP : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P :=
    KLOS.isInvertible_tensorPower L.1 (a : ℤ)
  haveI hN : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N :=
    KLOS.isInvertible_tensorPower L'.1 (b : ℤ)
  let Mm : X.Modules := (P ⊗ tensorPowerModule N (-1) : X.Modules)
  haveI hM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 Mm :=
    isInvertible_tensorSheaf_tensorPowerModule_neg_one P N
  refine ⟨⟨Mm, hM⟩, fun c hc => ?_⟩
  have hd : (height c).toNat = 1 := by rw [hc]; rfl
  have hdim : topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme ≤ (1 : ℕ) := by
    rw [dim_integralComponentAt, hc]; exact le_rfl
  have key : ∀ (Q : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 Q],
      cycleDegree k f Q c = intersectionNumber k f (Stacks.Chow.integralComponentAt c).subschemeι 1
        hdim (fun _ => Q) := fun Q _ => cycleDegree_eq_inum Q c 1 hd hdim
  show cycleDegree k f Mm c = (a : ℤ) * cycleDegree k f L.1 c - b * cycleDegree k f L'.1 c
  rw [key Mm, key L.1, key L'.1]
  have hadd := intersectionNumber_tensor k f (Stacks.Chow.integralComponentAt c).subschemeι 1 hdim 0
    (fun _ => P) (fun _ => N) (fun _ => Mm) (fun q hq => absurd (Subsingleton.elim q 0) hq)
    (fun q hq => absurd (Subsingleton.elim q 0) hq) (tensorInverseIso N P).symm
  have hPa := intersectionNumber_update_tensorPower k f
    (Stacks.Chow.integralComponentAt c).subschemeι 1 hdim (fun _ => L.1) 0 a
  have hNb := intersectionNumber_update_tensorPower k f
    (Stacks.Chow.integralComponentAt c).subschemeι 1 hdim (fun _ => L'.1) 0 b
  have e1 : Function.update (fun _ : Fin 1 => L.1) 0 (tensorPowerModule L.1 (a : ℤ)) =
      fun _ => P := by funext q; fin_cases q; simp [P]
  have e2 : Function.update (fun _ : Fin 1 => L'.1) 0 (tensorPowerModule L'.1 (b : ℤ)) =
      fun _ => N := by funext q; fin_cases q; simp [N]
  simp only [e1, e2] at hPa hNb
  linarith

end KLOS.P648.Hodge

end
