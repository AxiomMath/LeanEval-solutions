module

public import CFSG.LieType.Chevalley.GraphFixedCompatibleDiagonal
public import CFSG.LieType.Chevalley.GraphFixedD4TorusWords
public import CFSG.LieType.Chevalley.RootCharacterConjugation
public import CFSG.LieType.Chevalley.ParabolicGradedAction
public import LeanEval.Ore.Lie.ExcSmall.RoutePInst

/-!
# Level torus elements `levelElt ζ` (T-torus, part A)

`levelElt τ K ζ = rootDiagUnit (fun j => if j = routePNode τ then ζ else 1)`: central in the Levi
`parabolicLevi (routePJ τ)`, acting on `parabolicGraded d` by `ζ ^ d`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag} {K : Type} [Field K]

/-- the level torus element `ζ ^ (level)` -/
@[expose] def levelElt (τ : Tag) (K : Type) [Field K] (ζ : Kˣ) : ModGL τ K :=
  rootDiagUnit τ (fun j => if j = routePNode τ then ζ else 1)

theorem levelFun_mul (ζ ζ' : Kˣ) :
    ((fun j : Fin τ.rank => if j = routePNode τ then ζ else 1) *
      (fun j => if j = routePNode τ then ζ' else 1)) =
      fun j => if j = routePNode τ then ζ * ζ' else 1 := by
  funext j; by_cases h : j = routePNode τ <;> simp [h]

theorem levelElt_mul (ζ ζ' : Kˣ) :
    levelElt τ K ζ * levelElt τ K ζ' = levelElt τ K (ζ * ζ') := by
  unfold levelElt
  rw [← rootDiagUnit_mul, levelFun_mul]

theorem levelElt_one : levelElt τ K (1 : Kˣ) = 1 := by
  unfold levelElt
  have : (fun j : Fin τ.rank => if j = routePNode τ then (1 : Kˣ) else 1) = 1 := by
    funext j; simp
  rw [this, rootDiagUnit_one]

theorem levelElt_inv (ζ : Kˣ) : (levelElt τ K ζ)⁻¹ = levelElt τ K ζ⁻¹ := by
  rw [inv_eq_of_mul_eq_one_right]
  rw [levelElt_mul, mul_inv_cancel, levelElt_one]

theorem parabolicDegree_routePJ_tl (α : Fin τ.rank → ℤ) :
    parabolicDegree τ (routePJ τ) α = α (routePNode τ) := by
  classical
  unfold parabolicDegree routePJ
  rw [Finset.sum_eq_single (routePNode τ)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem levelElt_rootVec (ζ : Kˣ) {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    (levelElt τ K ζ : Module.End K (RootModule τ K)) (rootVec τ K α) =
      ((ζ ^ (α (routePNode τ)) : Kˣ) : K) • rootVec τ K α := by
  unfold levelElt
  change rootDiag _ (rootVec τ K α) = _
  rw [rootDiag_rootVec _ hα]
  congr 2
  unfold rootChar
  rw [Finset.prod_eq_single (routePNode τ)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem levelElt_hVec (ζ : Kˣ) (j : Fin τ.rank) :
    (levelElt τ K ζ : Module.End K (RootModule τ K)) (hVec τ K j) = hVec τ K j := by
  unfold levelElt
  change rootDiag _ (hVec τ K j) = _
  exact rootDiag_hVec _ j

theorem levelElt_act (ζ : Kˣ) {d : ℤ} {x : RootModule τ K}
    (hx : x ∈ parabolicGraded τ K (routePJ τ) d) :
    (levelElt τ K ζ : Module.End K (RootModule τ K)) x = ((ζ ^ d : Kˣ) : K) • x := by
  unfold parabolicGraded at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α, hα, hd, rfl⟩ | ⟨rfl, i, rfl⟩
    · rw [levelElt_rootVec ζ hα, ← parabolicDegree_routePJ_tl (τ := τ) α, hd]
    · simp [levelElt_hVec]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, hx, smul_comm]

end CFSG.LeanEval.Ore.ExcResidue
