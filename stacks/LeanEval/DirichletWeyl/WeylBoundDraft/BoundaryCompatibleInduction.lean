module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryOriginalMixedRow
public import LeanEval.DirichletWeyl.WeylBoundDraft.PureAxisInducing
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCompatibleNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryCompatibleInduction
open Complex BoundaryCompatibleNormalForm BoundaryPartialFourierDecomposition

/-- At a genuine empty transverse factor the compatible row is the original pure axis. -/
theorem eq_axis {q : ℕ} [NeZero q] (h : q.Coprime 1)
    (χ : DirichletCharacter ℂ q) (κ : DirichletCharacter ℂ q) (η : DirichletCharacter ℂ 1)
    (K : ZMod q×ZMod q→ℂ)
    (hK : ∀ c d : ℤ,K ((c:ZMod q),(d:ZMod q))=
      BoundarySeparatedRow.row h κ η (c:ZMod (q*1)) (d:ZMod (q*1)))
    (hc : ∀ z : ℤ,((χ⁻¹)^2) (z:ZMod q)=κ (z:ZMod q)*η (z:ZMod 1)) :
    K=fun cd=>axis (AxisTwistCharacters.character χ) cd.1 cd.2 := by
  have hk : κ=AxisTwistCharacters.character χ := by
    apply MulChar.ext'
    intro z
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective z
    have H := hc z
    rw [Subsingleton.elim (z:ZMod 1) 1,map_one,mul_one] at H
    exact H.symm
  funext cd
  obtain ⟨c,hc'⟩ := ZMod.intCast_surjective cd.1
  obtain ⟨d,hd'⟩ := ZMod.intCast_surjective cd.2
  have H := hK c d
  rw [BoundarySeparatedRow.right_one,hk,hc',hd'] at H
  exact H

/-- Any property of the literal compatible row and its scalar denominator may be checked
on mixed rows and the true empty-transverse pure-axis row. -/
theorem of_form
    (P : ∀ (q : ℕ) [NeZero q],DirichletCharacter ℂ q→DirichletCharacter ℂ q→
      (ZMod q×ZMod q→ℂ)→Prop)
    (haxis : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      P q χ (AxisTwistCharacters.character χ)
        (fun cd=>axis (AxisTwistCharacters.character χ) cd.1 cd.2))
    (hmixed : ∀ (a b : ℕ) [NeZero a] [NeZero b] (h : a.Coprime b) (_hb : 1<b)
      (χ : DirichletCharacter ℂ (a*b)),
      P (a*b) χ (MixedInducingPair.psi h χ) (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2))
    {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q) (K : ZMod q×ZMod q→ℂ)
    (hK : HasForm χ K) (hψ : BoundaryScalarProjection.HasCharacter ψ K) : P q χ ψ K := by
  obtain ⟨a,b,hq,h,κ,η,hK,hc⟩ := hK
  by_cases hb : b=1
  · subst b
    simp only [mul_one] at hq
    subst a
    have he := eq_axis h χ κ η K hK hc
    rw [he] at hψ ⊢
    have hn : (fun cd : ZMod q×ZMod q=>axis (AxisTwistCharacters.character χ) cd.1 cd.2)≠0 := by
      intro hz
      have H := congrFun hz (0,1)
      simp only [axis,ite_true,map_one,Pi.zero_apply] at H
      exact one_ne_zero H
    have hs := BoundaryOriginalMixedRow.character_unique ψ _ _ hn hψ (PureAxisInducing.hasCharacter χ)
    rw [hs]
    exact haxis q χ
  · subst q
    have : NeZero a := ⟨fun hz=>NeZero.ne (a*b) (by rw [hz,zero_mul])⟩
    have : NeZero b := ⟨fun hz=>NeZero.ne (a*b) (by rw [hz,mul_zero])⟩
    have hb' : 1<b := by have := NeZero.pos b;omega
    have he := BoundaryOriginalMixedRow.eq_mixed h hb' χ κ η K hK hc
    rw [he] at hψ ⊢
    rw [BoundaryOriginalMixedRow.scalar_eq h hb' χ ψ hψ]
    exact hmixed a b h hb' χ

end DirichletWeylBound.BoundaryCompatibleInduction
