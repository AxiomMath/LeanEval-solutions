module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryRowSpace
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteMatrixSubmoduleDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCRTSlice
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCRTRight

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryRowSpaceCRT

open Complex CharacterCRT BoundaryRowSpace

/-- Every exact global boundary row is a finite sum of tensors of exact local boundary rows.
All three laws, including nonunit scalar support, are preserved in both factors. -/
theorem decompose {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (χ ψ : DirichletCharacter ℂ (m*n)) (K : ZMod (m*n) → ZMod (m*n) → ℂ)
    (hK : (fun cd => K cd.1 cd.2) ∈ space χ ψ) :
    let e := ZMod.chineseRemainder h
    ∃ (A : ZMod m × ZMod m → space (leftFactor e χ) (leftFactor e ψ))
      (B : ZMod m × ZMod m → space (rightFactor e χ) (rightFactor e ψ)),
      ∀ c d, K c d = ∑ i : ZMod m × ZMod m,
        (A i : ZMod m × ZMod m → ℂ) ((e c).1,(e d).1) *
        (B i : ZMod n × ZMod n → ℂ) ((e c).2,(e d).2) := by
  classical
  let e := ZMod.chineseRemainder h
  let F : (ZMod m × ZMod m) → (ZMod n × ZMod n) → ℂ := fun a b =>
    K (e.symm (a.1,b.1)) (e.symm (a.2,b.2))
  obtain ⟨hKU,hKD,hKS⟩ := hK
  have hL (b : ZMod n × ZMod n) : (fun a => F a b) ∈ space (leftFactor e χ) (leftFactor e ψ) := by
    have hd := BoundaryCRTSlice.diagonal e K ((χ⁻¹)^2) hKD b.1 b.2
    rw [BoundaryCRTSlice.inverse_square] at hd
    exact ⟨BoundaryCRTSlice.unipotent e K hKU b.1 b.2,hd,
      BoundaryCRTSlice.scaling e K ψ hKS b.1 b.2⟩
  have hR (a : ZMod m × ZMod m) : F a ∈ space (rightFactor e χ) (rightFactor e ψ) := by
    have hd := BoundaryCRTRight.diagonal e K ((χ⁻¹)^2) hKD a.1 a.2
    rw [BoundaryCRTRight.inverse_square] at hd
    exact ⟨BoundaryCRTRight.unipotent e K hKU a.1 a.2,hd,
      BoundaryCRTRight.scaling e K ψ hKS a.1 a.2⟩
  obtain ⟨A,B,hAB⟩ := FiniteMatrixSubmoduleDecomposition.exists_tensor _ _ F hL hR
  refine ⟨A,B,?_⟩
  intro c d
  simpa only [F,Prod.mk.eta,e.symm_apply_apply] using
    hAB ((e c).1,(e d).1) ((e c).2,(e d).2)

end DirichletWeylBound.BoundaryRowSpaceCRT
