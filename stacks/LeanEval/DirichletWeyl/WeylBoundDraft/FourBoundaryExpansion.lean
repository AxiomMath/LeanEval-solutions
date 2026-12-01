module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourBoundaryAtomFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFourDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryRowCompatibleExpansion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourBoundaryExpansion
open Classical Complex CharacterCRT BoundaryRowSpace FourBoundaryAtomFamily AllCuspLogPackets
variable {m : ℕ} [NeZero m]

omit [NeZero m] in
/-- Tensoring a fixed four-row respects the actual finite odd coefficient expansion. -/
theorem tensor_finsupp (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (r : Fin 3) (C : OddAtom h χ ψ→₀ℂ) :
    BoundaryAtomTensor.value h (FourBoundaryBasisCore.row r) (C.sum fun A z=>z•A.val)=
      C.sum (fun A z=>z•value h χ ψ (r,A)) := by
  funext x
  simp only [BoundaryAtomTensor.value,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,value,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  ring

/-- Every exact odd boundary slice tensored with a literal four-row is in the span
of the complete distinct tensor family. -/
theorem slice_mem_span (h : (4:ℕ).Coprime m) (hm : m.IsCubeFree')
    (χ ψ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive) (r : Fin 3)
    (B : space (rightFactor (ZMod.chineseRemainder h) χ)
      (rightFactor (ZMod.chineseRemainder h) ψ)) :
    BoundaryAtomTensor.value h (FourBoundaryBasisCore.row r) B∈
      Submodule.span ℂ (Set.range (value h χ ψ)) := by
  obtain ⟨C,hC,_⟩ := BoundaryRowCompatibleExpansion.finite_sum hm (odd h) _ _
    (CharacterCRT.factors_isPrimitive h χ hχ).2 B B.property
  rw [←hC,tensor_finsupp h χ ψ]
  apply Submodule.sum_mem
  intro A _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨(r,A),rfl⟩

/-- The literal original cusp row belongs to the span of all three four-strata times
all distinct fixed-character odd atoms. This is exhaustive and retains m=1. -/
theorem row_mem_span (h : (4:ℕ).Coprime m) (hm : m.IsCubeFree')
    (χ ψ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive) (j : SingularCusp χ) :
    AllCuspResidueGram.row χ j ψ∈Submodule.span ℂ (Set.range (value h χ ψ)) := by
  obtain ⟨B,Z,U,M,hrow⟩ := AllCuspFourDecomposition.decompose h χ j ψ
  have he : AllCuspResidueGram.row χ j ψ=
      ∑ i : ZMod 4×ZMod 4,
        (Z i•BoundaryAtomTensor.value h (FourBoundaryBasisCore.row 0) (B i)+
         U i•BoundaryAtomTensor.value h (FourBoundaryBasisCore.row 1) (B i)+
         M i•BoundaryAtomTensor.value h (FourBoundaryBasisCore.row 2) (B i)) := by
    funext x
    simpa [AllCuspResidueGram.row,FourBoundaryBasisCore.row] using hrow x.1 x.2
  rw [he]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (slice_mem_span h hm χ ψ hχ 0 (B i))
    · exact Submodule.smul_mem _ _ (slice_mem_span h hm χ ψ hχ 1 (B i))
  · exact Submodule.smul_mem _ _ (slice_mem_span h hm χ ψ hχ 2 (B i))

/-- Actual original row coefficients indexed by the exhaustive finite tensor family,
independent of the evaluation point. -/
theorem expansion (h : (4:ℕ).Coprime m) (hm : m.IsCubeFree')
    (χ ψ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive)
    [Fintype (OddAtom h χ ψ)] :
    ∃ p : SingularCusp χ→Index h χ ψ→ℂ,
      ∀ j x,AllCuspResidueGram.row χ j ψ x=∑ a,p j a*value h χ ψ a x := by
  have he (j : SingularCusp χ) : ∃ p : Index h χ ψ→ℂ,
      ∀ x,AllCuspResidueGram.row χ j ψ x=∑ a,p a*value h χ ψ a x := by
    obtain ⟨C,hC⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (row_mem_span h hm χ ψ hχ j)
    refine ⟨C,?_⟩
    intro x
    rw [Finsupp.sum_fintype C _ (by intro a; simp only [zero_smul])] at hC
    have hh := congrFun hC x
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hh.symm
  choose p hp using he
  exact ⟨p,hp⟩

end DirichletWeylBound.FourBoundaryExpansion
