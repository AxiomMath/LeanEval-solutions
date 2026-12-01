module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspResidueGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicBoundaryFunction
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowScalarGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspGlobalScaling

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspBoundaryFrame
open Classical Complex Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspCellCode
open AllCuspBoundaryBasis KloostermanCosets
open scoped ComplexConjugate MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual global row before projection to a scalar character. -/
def raw (j : SingularCusp χ) (x : ZMod q × ZMod q) : ℂ :=
  let v := BinaryLatticeAction.act
    (AllCuspFiniteRowKernel.reduce q (RationalCuspAtlas.matrix j.val)) ![x.2,x.1]
  AllCuspFiniteRowKernel.rowKernel χ j j (v 1) (v 0)

lemma sum_projected (j : SingularCusp χ) (x : ZMod q × ZMod q) :
    (∑ ψ : DirichletCharacter ℂ q,AllCuspResidueGram.row χ j ψ x)=raw χ j x := by
  simp only [AllCuspResidueGram.row,AllCuspGlobalCoefficient.ringCoefficient_global,
    AllCuspGlobalCoefficient.ringCoefficient_project]
  exact FiniteRowCharacterProjection.sum_project ⟨q,NeZero.pos q⟩ _ _ _

lemma raw_bottom (j : SingularCusp χ) (g : SL(2,ℤ)) :
    (width χ j:ℂ)/(q:ℂ)*raw χ j ((g 1 0:ZMod q),(g 1 1:ZMod q))=
      AllCuspBoundaryBasis.value χ j g := by
  unfold raw AllCuspBoundaryBasis.value
  congr 1; simp [BinaryLatticeAction.act,BinaryPrimitiveAction.mul_entry,
    AllCuspFiniteRowKernel.reduce_entry,add_comm]

lemma at_nonsingular (j : SingularCusp χ) (k : RationalCuspAtlas.Orbits q)
    (hk : ¬CuspNebentypus.Singular χ (RationalCuspAtlas.matrix k)) :
    AllCuspBoundaryBasis.value χ j (RationalCuspAtlas.matrix k)⁻¹=0 :=
  CuspBoundaryDetermination.zero_of_nonsingular χ (AllCuspBoundaryBasis.data χ j) _ hk

/-- Distinct original cusp boundary rows have disjoint support on every integral matrix. -/
lemma support_separated (i j : SingularCusp χ) (hij : i≠j) (g : SL(2,ℤ)) :
    AllCuspBoundaryBasis.value χ i g=0 ∨ AllCuspBoundaryBasis.value χ j g=0 := by
  obtain ⟨k,γ,n,hg | hg⟩ := IntegralCuspDecomposition.exists_cusp q g
  all_goals
    have hk : AllCuspBoundaryBasis.value χ i (RationalCuspAtlas.matrix k)⁻¹=0 ∨
        AllCuspBoundaryBasis.value χ j (RationalCuspAtlas.matrix k)⁻¹=0 := by
      by_cases hs : CuspNebentypus.Singular χ (RationalCuspAtlas.matrix k)
      · let k' : SingularCusp χ := ⟨k,hs⟩
        change AllCuspBoundaryBasis.value χ i (RationalCuspAtlas.matrix k'.val)⁻¹=0 ∨
          AllCuspBoundaryBasis.value χ j (RationalCuspAtlas.matrix k'.val)⁻¹=0
        rw [value_cusp,value_cusp]
        by_cases hki : k'=i
        · right; simp [hki,hij]
        · left; simp [hki]
      · exact Or.inl (at_nonsingular χ i k hs)
    rcases hk with hk | hk
    · left
      simp only [hg,value_neg,value_right,value_translate,hk,zero_mul]
    · right
      simp only [hg,value_neg,value_right,value_translate,hk,zero_mul]

/-- The true normalized boundary basis takes either zero or a unit-modulus value. -/
lemma norm_zero_or_one (j : SingularCusp χ) (g : SL(2,ℤ)) :
    ‖AllCuspBoundaryBasis.value χ j g‖=0 ∨ ‖AllCuspBoundaryBasis.value χ j g‖=1 := by
  obtain ⟨k,γ,n,hg | hg⟩ := IntegralCuspDecomposition.exists_cusp q g
  all_goals
    have hk : ‖AllCuspBoundaryBasis.value χ j (RationalCuspAtlas.matrix k)⁻¹‖=0 ∨
        ‖AllCuspBoundaryBasis.value χ j (RationalCuspAtlas.matrix k)⁻¹‖=1 := by
      by_cases hs : CuspNebentypus.Singular χ (RationalCuspAtlas.matrix k)
      · let k' : SingularCusp χ := ⟨k,hs⟩
        change ‖AllCuspBoundaryBasis.value χ j (RationalCuspAtlas.matrix k'.val)⁻¹‖=0 ∨
          ‖AllCuspBoundaryBasis.value χ j (RationalCuspAtlas.matrix k'.val)⁻¹‖=1
        rw [value_cusp]
        by_cases hkj : k'=j <;> simp [hkj]
      · rw [at_nonsingular χ j k hs,norm_zero];exact Or.inl rfl
    simpa only [hg,value_neg,value_right,value_translate,norm_mul,norm_nebentypus,mul_one] using hk

/-- Support separation before scalar projection, on every liftable original residue row. -/
lemma raw_support_separated (i j : SingularCusp χ) (hij : i≠j) (g : SL(2,ℤ)) :
    raw χ i ((g 1 0:ZMod q),(g 1 1:ZMod q))=0 ∨
      raw χ j ((g 1 0:ZMod q),(g 1 1:ZMod q))=0 := by
  have hz (k : SingularCusp χ) : (width χ k:ℂ)/(q:ℂ)≠0 :=
    div_ne_zero (by exact_mod_cast (width χ k).ne_zero) (by exact_mod_cast NeZero.ne q)
  rcases support_separated χ i j hij g with hi | hj
  · exact Or.inl ((mul_eq_zero.mp ((raw_bottom χ i g).trans hi)).resolve_left (hz i))
  · exact Or.inr ((mul_eq_zero.mp ((raw_bottom χ j g).trans hj)).resolve_left (hz j))

/-- Finite interpolation at literal primitive integral rows, with the original width/q coefficients. -/
lemma reconstruction (K : (Fin 2→ZMod q)→ℂ)
    (heven : ∀ v,K (-v)=K v)
    (hK : ∀ (γ : CongruenceSubgroup.Gamma0 q) v,
      K (BinaryLatticeAction.act (AllCuspFiniteRowKernel.reduce q γ.val) v)=
        K v*nebentypus χ γ) (g : SL(2,ℤ)) :
    K (PeriodicBoundaryFunction.bottom (q:=q) g)=
      ∑ j : SingularCusp χ,
        K (PeriodicBoundaryFunction.bottom (q:=q) (RationalCuspAtlas.matrix j.val)⁻¹)*
        ((width χ j:ℂ)/(q:ℂ)*raw χ j ((g 1 0:ZMod q),(g 1 1:ZMod q))) := by
  let F : CuspBoundaryDetermination.Data χ := {
    toFun := fun g=>K (PeriodicBoundaryFunction.bottom (q:=q) g)
    translate := by intro n g;rw [PeriodicBoundaryFunction.bottom_translate]
    neg := by intro g;rw [PeriodicBoundaryFunction.bottom_neg,heven]
    right := by intro g γ;rw [PeriodicBoundaryFunction.bottom_mul,hK] }
  have H := AllCuspBoundaryBasis.expansion χ F g
  simpa only [F,raw_bottom] using H

/-- Distinct scalar characters are orthogonal for the actual global cusp rows in residue space.
This is not a claim that the cusp-index matrix is diagonal. -/
lemma projected_residue_orthogonal (i j : SingularCusp χ)
    (ψ φ : DirichletCharacter ℂ q) (hne : ψ≠φ) :
    FiniteRowScalarGram.value (fun c d=>AllCuspResidueGram.row χ i ψ (c,d))
      (fun c d=>AllCuspResidueGram.row χ j φ (c,d))=0 := by
  have hs (k : SingularCusp χ) (η : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) (c d : ZMod q) :
      AllCuspResidueGram.row χ k η ((u:ZMod q)*c,(u:ZMod q)*d)=
        η u*AllCuspResidueGram.row χ k η (c,d) := by
    unfold AllCuspResidueGram.row
    convert AllCuspGlobalScaling.scaling χ k η (u:ZMod q) ![d,c] using 1
    congr 1
    funext k
    fin_cases k <;> rfl
  exact FiniteRowScalarGram.orthogonal _ _ ψ φ (hs i ψ) (hs j φ) hne

end DirichletWeylBound.AllCuspBoundaryFrame
