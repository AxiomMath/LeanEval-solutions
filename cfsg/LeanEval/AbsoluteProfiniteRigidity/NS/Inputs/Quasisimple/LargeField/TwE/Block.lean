module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.TwE.Torus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Sur

/-!
# Node `lf-TwE-block`: each relative simple root group is `StdCover`ed

`γ = compatDiagAutHom u * fieldActor σ δ` acts by `twRoot sg a c ↦ twRoot sg a (μ φ(c))`
(`μ = u a` or `(u a)⁻¹`, `φ = orbitFieldRestrict δ a`); with the torus `fixedOrbitH a lam`
(acting by `lam²`) one slot gives `t ↦ μ lam² φ(t) − t`; `sur_a` over `F_a` (`c = 2`, four slots).
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.TwE

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  NikolovSegal.Quasisimple.LargeField NikolovSegal.Quasisimple.LargeField.A
  NikolovSegal.Quasisimple.LargeField.E

variable {t : TwistTag} {K : Type} [Field K] [Finite K] {σ : K ≃+* K}

theorem tw_act (γ : MulAut (TwC t K σ)) (hγ : γ ∈ twStd t K σ) (sg : Bool)
    (a : Fin t.foldedTag.rank) : ∃ μ : TwF t K σ a, μ ≠ 0 ∧ ∃ φ : TwF t K σ a ≃+* TwF t K σ a,
      ∀ c, γ (twRoot t K σ sg a c) = twRoot t K σ sg a (μ * φ c) := by
  obtain ⟨u, δ, rfl⟩ := hγ
  cases sg
  · refine ⟨(u a : TwF t K σ a), Units.ne_zero _, orbitFieldRestrict t σ δ a, fun c => ?_⟩
    simp only [twRoot, Bool.false_eq_true, if_false]
    rw [MulAut.mul_apply, fieldActor_fixedOrbitX, compatDiagAutHom_fixedOrbitX]
  · refine ⟨(((u a)⁻¹ : (TwF t K σ a)ˣ) : TwF t K σ a), Units.ne_zero _,
      orbitFieldRestrict t σ δ a, fun c => ?_⟩
    simp only [twRoot, if_true]
    rw [MulAut.mul_apply, fieldActor_fixedOrbitY, compatDiagAutHom_fixedOrbitY]

theorem tw_block_sg (sg : Bool) (a : Fin t.foldedTag.rank)
    (hK : 2 * (2 + 1) < Nat.card (TwF t K σ a)) :
    StdCover (Set.range (twRoot t K σ sg a)) (twStd t K σ) (2 + 2) := by
  intro γ hγ
  have hact := fun l : Fin (2 + 2) => tw_act (γ l) (hγ l) sg a
  choose μ hμ φ hφ using hact
  obtain ⟨lam, hne, hsur⟩ := sur_a (M := 2 + 2) (c := 2) (by omega) hK φ μ hμ
    (fun _ => 2) (fun _ => ⟨by norm_num, le_rfl⟩)
  choose h hh using fun l => tw_torus (t := t) (K := K) (σ := σ) sg a (Units.mk0 (lam l) (hne l))
  refine ⟨h, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨s, hs⟩ := hsur y
  refine ⟨fun l => twRoot t K σ sg a (s l), fun _ => Set.mem_univ _, ?_⟩
  have key : ∀ l, twComm (MulAut.conj (h l) * γ l) (twRoot t K σ sg a (s l)) =
      twRoot t K σ sg a (μ l * (lam l) ^ 2 * φ l (s l) - s l) := by
    intro l
    unfold twComm
    rw [MulAut.mul_apply, hφ, MulAut.conj_apply, hh, twRoot_neg, ← twRoot_add]
    congr 1
    simp only [Units.val_mk0]
    ring
  simp only [key]
  rw [twRoot_inj_prod]
  congr 1

end NikolovSegal.Quasisimple.LargeField.TwE
