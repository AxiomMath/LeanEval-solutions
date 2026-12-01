module

public import LeanEval.DirichletWeyl.WeylBoundDraft.IntegralCuspDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspNebentypus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspBoundaryDetermination
open Classical Complex Matrix.SpecialLinearGroup RationalCuspAtlas CuspStabilizer KloostermanCosets
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- A genuine arithmetic boundary function: translation and central-sign invariant on the left,
with the original nebentypus on the right. -/
structure Data where
  toFun : SL(2,ℤ)→ℂ
  translate : ∀ (n : ℤ) (g : SL(2,ℤ)),toFun (translation n*g)=toFun g
  neg : ∀ g : SL(2,ℤ),toFun (-g)=toFun g
  right : ∀ (g : SL(2,ℤ)) (γ : CongruenceSubgroup.Gamma0 q),toFun (g*γ.val)=toFun g*nebentypus χ γ

lemma at_cusp_stabilizer (F : Data χ) (σ : SL(2,ℤ)) (γ : CongruenceSubgroup.Gamma0 q)
    (hγ : γ ∈ stabilizer q σ) : F.toFun σ⁻¹=F.toFun σ⁻¹*nebentypus χ γ := by
  obtain ⟨n,hn | hn⟩ := (fixes_iff σ γ.val).mp hγ
  · have he : σ⁻¹*γ.val=translation n*σ⁻¹ := by rw [hn,CuspWidthArithmetic.conjugateTranslation];group
    rw [←F.right,he,F.translate]
  · have he : σ⁻¹*γ.val= -(translation n*σ⁻¹) := by
      rw [hn,CuspWidthArithmetic.conjugateTranslation,mul_neg]
      congr 1
      group
    rw [←F.right,he,F.neg,F.translate]

/-- A nonsingular cusp contributes zero for every actual arithmetic boundary function. -/
lemma zero_of_nonsingular (F : Data χ) (σ : SL(2,ℤ)) (hσ : ¬CuspNebentypus.Singular χ σ) :
    F.toFun σ⁻¹=0 := by
  obtain ⟨γ,hγ⟩ := not_forall.mp hσ
  obtain ⟨hγ,hne⟩ := not_imp.mp hγ
  by_contra hf
  have h := at_cusp_stabilizer χ F σ γ hγ
  have he : F.toFun σ⁻¹*nebentypus χ γ=F.toFun σ⁻¹*1 := by simpa only [mul_one] using h.symm
  exact hne (mul_left_cancel₀ hf he)

/-- The genuine singular-cusp values determine a boundary function on every integral matrix. -/
lemma ext (F G : Data χ)
    (h : ∀ (j : Orbits q),CuspNebentypus.Singular χ (matrix j)→F.toFun (matrix j)⁻¹=G.toFun (matrix j)⁻¹) :
    F.toFun=G.toFun := by
  have hc (j : Orbits q) : F.toFun (matrix j)⁻¹=G.toFun (matrix j)⁻¹ := by
    by_cases hj : CuspNebentypus.Singular χ (matrix j)
    · exact h j hj
    · rw [zero_of_nonsingular χ F _ hj,zero_of_nonsingular χ G _ hj]
  funext g
  obtain ⟨j,γ,n,hg | hg⟩ := IntegralCuspDecomposition.exists_cusp q g
  · rw [hg,F.right,G.right,F.translate,G.translate,hc]
  · rw [hg,F.neg,G.neg,F.right,G.right,F.translate,G.translate,hc]

end DirichletWeylBound.CuspBoundaryDetermination
