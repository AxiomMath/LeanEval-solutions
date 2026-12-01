module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspBoundaryRawSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePrimitiveIntegralLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowProjectionGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFiniteBoundaryFrame
open Classical Complex Matrix Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspCellCode
open AllCuspFiniteRowKernel AllCuspBoundaryFrame FiniteTopRowAction
open scoped ComplexConjugate MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- An actual nonzero raw boundary row has a determinant-one finite top-row fiber. -/
lemma raw_nonempty_fiber (j : SingularCusp χ) (x : ZMod q × ZMod q)
    (hx : raw χ j x≠0) : Nonempty (FiniteTopRows.Row x.1 x.2) := by
  rw [AllCuspBoundaryRawSupport.raw_eq] at hx
  let M := reduce q (RationalCuspAtlas.matrix j.val)
  have h : Nonempty (FiniteTopRows.Row (rowMul M x).1 (rowMul M x).2) := by
    by_contra hn
    let := not_nonempty_iff.mp hn
    exact hx (by simp [rowKernel,M])
  exact h.map (equivalence M x.1 x.2).symm

lemma raw_zero_of_nonprimitive (j : SingularCusp χ) (x : ZMod q × ZMod q)
    (hx : ¬Nonempty (FiniteTopRows.Row x.1 x.2)) : raw χ j x=0 := by
  by_contra hn
  exact hx (raw_nonempty_fiber χ j x hn)

/-- Distinct actual cusp rows have disjoint support on all finite residues, including q=1. -/
lemma support_separated (i j : SingularCusp χ) (hij : i≠j) (x : ZMod q × ZMod q) :
    raw χ i x=0 ∨ raw χ j x=0 := by
  by_cases hi : raw χ i x=0
  · exact Or.inl hi
  obtain ⟨g,hc,hd⟩ := FinitePrimitiveIntegralLift.exists_bottom x.1 x.2
    (raw_nonempty_fiber χ i x hi)
  simpa only [hc,hd,Prod.eta] using AllCuspBoundaryFrame.raw_support_separated χ i j hij g

/-- Exact orthogonality of the unprojected cusp frame in counting residue measure. -/
lemma raw_orthogonal (i j : SingularCusp χ) (hij : i≠j) :
    FiniteRowScalarGram.value (fun c d=>raw χ i (c,d)) (fun c d=>raw χ j (c,d))=0 :=
  FiniteRowScalarGram.support_separated _ _ (fun c d=>support_separated χ i j hij (c,d))

/-- Exact unprojected Gram diagonal with the original width normalization. -/
lemma raw_square (j : SingularCusp χ) :
    FiniteRowScalarGram.value (fun c d=>raw χ j (c,d)) (fun c d=>raw χ j (c,d))=
      (q:ℂ)^2*(Nat.totient q:ℂ)/(width χ j:ℂ) := by
  have h := congrArg (fun x : ℝ=>(x:ℂ)) (AllCuspBoundaryRawSupport.sum_norm_sq χ j)
  rw [Fintype.sum_prod_type] at h
  simpa only [FiniteRowScalarGram.value,ofReal_sum,ofReal_div,ofReal_mul,ofReal_pow,
    ofReal_natCast,←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self] using h

/-- Scalar projection commutes with the literal global cusp pullback. -/
lemma projected_eq (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (x : ZMod q × ZMod q) :
    AllCuspResidueGram.row χ j ψ x=
      FiniteRowCharacterProjection.project ⟨q,NeZero.pos q⟩ (fun c d=>raw χ j (c,d)) ψ x.1 x.2 := by
  simp only [AllCuspResidueGram.row,AllCuspGlobalCoefficient.ringCoefficient_global,
    AllCuspGlobalCoefficient.ringCoefficient_project,FiniteRowCharacterProjection.project,raw]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  have he := BinaryLatticeAction.act_scale (reduce q (RationalCuspAtlas.matrix j.val))
    ((u⁻¹:(ZMod q)ˣ):ZMod q) ![x.2,x.1]
  congr 1
  · exact (congrFun he 1).symm
  · exact (congrFun he 0).symm

omit [NeZero q] in
/-- Primitive support is preserved under every scalar preimage. -/
lemma primitive_of_scale (a : ZMod q) (x : ZMod q × ZMod q)
    (h : Nonempty (FiniteTopRows.Row (a*x.1) (a*x.2))) :
    Nonempty (FiniteTopRows.Row x.1 x.2) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨⟨(p.1*a,p.2*a),by dsimp;linear_combination hp⟩⟩

lemma projected_zero_of_nonprimitive (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (x : ZMod q × ZMod q) (hx : ¬Nonempty (FiniteTopRows.Row x.1 x.2)) :
    AllCuspResidueGram.row χ j ψ x=0 := by
  rw [projected_eq]
  change (q.totient:ℂ)⁻¹*(∑ u : (ZMod q)ˣ,ψ (u:ZMod q)*
    raw χ j (((u⁻¹:(ZMod q)ˣ):ZMod q)*x.1,((u⁻¹:(ZMod q)ˣ):ZMod q)*x.2))=0
  have he (u : (ZMod q)ˣ) : raw χ j (((u⁻¹:(ZMod q)ˣ):ZMod q)*x.1,
      ((u⁻¹:(ZMod q)ˣ):ZMod q)*x.2)=0 :=
    raw_zero_of_nonprimitive χ j _ (fun h=>hx (primitive_of_scale _ x h))
  simp only [he,mul_zero,Finset.sum_const_zero]

/-- Every original projected cusp row reconstructs in the actual raw finite frame. -/
lemma projected_reconstruction (i : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (x : ZMod q × ZMod q) :
    AllCuspResidueGram.row χ i ψ x=
      ∑ j : SingularCusp χ,AllCuspResidueGram.row χ i ψ
        (((RationalCuspAtlas.matrix j.val)⁻¹ 1 0:ZMod q),
          ((RationalCuspAtlas.matrix j.val)⁻¹ 1 1:ZMod q))*
        ((width χ j:ℂ)/(q:ℂ)*raw χ j x) := by
  by_cases hx : Nonempty (FiniteTopRows.Row x.1 x.2)
  · obtain ⟨g,hc,hd⟩ := FinitePrimitiveIntegralLift.exists_bottom x.1 x.2 hx
    have h := AllCuspBoundaryFrame.reconstruction χ
      (BinaryEpsteinGCDCoefficient.ringCoefficient q (AllCuspGlobalCoefficient.globalCoefficient χ i ψ))
      (AllCuspGlobalCoefficient.global_even χ i ψ)
      (AllCuspGlobalCoefficient.global_right χ i ψ) g
    simpa only [PeriodicBoundaryFunction.bottom,AllCuspResidueGram.row,hc,hd,Prod.eta] using h
  · rw [projected_zero_of_nonprimitive χ i ψ x hx]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [raw_zero_of_nonprimitive χ j x hx,mul_zero,mul_zero]

end DirichletWeylBound.AllCuspFiniteBoundaryFrame
