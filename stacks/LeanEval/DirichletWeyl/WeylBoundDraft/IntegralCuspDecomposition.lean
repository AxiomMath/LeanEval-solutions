module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RationalCuspAtlas
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspStabilizer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.IntegralCuspDecomposition
open Matrix Matrix.SpecialLinearGroup RationalCuspAtlas CuspStabilizer KloostermanCosets OnePoint
open scoped MatrixGroups
variable (q : ℕ) [NeZero q]

/-- Every actual integral matrix belongs to one genuine cusp orbit, with both central signs and
an explicit integral translation retained. -/
lemma exists_cusp (g : SL(2,ℤ)) : ∃ (j : Orbits q) (γ : CongruenceSubgroup.Gamma0 q) (n : ℤ),
    g=translation n*(matrix j)⁻¹*γ.val ∨ g= -(translation n*(matrix j)⁻¹*γ.val) := by
  have hc : IsCusp (mapGL ℝ g⁻¹ • (∞ : OnePoint ℝ)) (realGroup q) := by
    apply (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (realGroup q)).mpr
    exact isCusp_SL2Z_iff'.mpr ⟨g⁻¹,rfl⟩
  obtain ⟨j,γ,hγ⟩ := complete (mapGL ℝ g⁻¹ • (∞ : OnePoint ℝ)) hc
  have ht : mapGL ℝ (g*γ.val*matrix j) • (∞ : OnePoint ℝ)=∞ := by
    rw [map_mul,map_mul,mul_smul,mul_smul,hγ,map_inv,smul_inv_smul]
  obtain ⟨n,hn | hn⟩ := (triangular_iff _).mp ((infinity_iff _).mp ht)
  · refine ⟨j,γ⁻¹,n,Or.inl ?_⟩
    calc
      g=(g*γ.val*matrix j)*(matrix j)⁻¹*γ.val⁻¹ := by group
      _=_ := by rw [hn];rfl
  · refine ⟨j,γ⁻¹,n,Or.inr ?_⟩
    calc
      g=(g*γ.val*matrix j)*(matrix j)⁻¹*γ.val⁻¹ := by group
      _=_ := by rw [hn];simp only [neg_mul];rfl

end DirichletWeylBound.IntegralCuspDecomposition
