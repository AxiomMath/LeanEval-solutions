module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowScalarGramCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryPartialFourierDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourTensorRows

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteRowScalarGram
open Classical Complex
open scoped ComplexConjugate

lemma axis_transverse {q : ℕ} [NeZero q] (κ η : DirichletCharacter ℂ q) :
    value (BoundaryPartialFourierDecomposition.axis κ)
      (BoundaryPartialFourierDecomposition.transverse η)=0 := by
  apply support_separated
  intro c d
  by_cases hc : c=0
  · right; simp [BoundaryPartialFourierDecomposition.transverse,hc]
  · left; simp [BoundaryPartialFourierDecomposition.axis,hc]

lemma four_zero_unit : value BoundaryFourTensorRows.zeroRow BoundaryFourTensorRows.unitRow=0 := by
  apply support_separated
  intro c d
  by_cases hc : c=0
  · right; subst c
    have h : ¬IsUnit (0:ZMod 4) := by decide +kernel
    simp [BoundaryFourTensorRows.unitRow,h]
  · left; simp [BoundaryFourTensorRows.zeroRow,hc]

lemma four_zero_middle : value BoundaryFourTensorRows.zeroRow BoundaryFourTensorRows.middleRow=0 := by
  apply support_separated
  intro c d
  by_cases hc : c=0
  · right; subst c
    have h : (0:ZMod 4)≠2 := by decide +kernel
    simp [BoundaryFourTensorRows.middleRow,h]
  · left; simp [BoundaryFourTensorRows.zeroRow,hc]

lemma four_unit_middle : value BoundaryFourTensorRows.unitRow BoundaryFourTensorRows.middleRow=0 := by
  apply support_separated
  intro c d
  by_cases hc : c=2
  · left; subst c
    have h : ¬IsUnit (2:ZMod 4) := by decide +kernel
    simp [BoundaryFourTensorRows.unitRow,h]
  · right; simp [BoundaryFourTensorRows.middleRow,hc]

/-- Exact counting-measure norm of every local axis row, including modulus one. -/
lemma axis_square {q : ℕ} [NeZero q] (κ : DirichletCharacter ℂ q) :
    value (BoundaryPartialFourierDecomposition.axis κ)
      (BoundaryPartialFourierDecomposition.axis κ)=(q.totient:ℂ) := by
  simp only [value,BoundaryPartialFourierDecomposition.axis]
  have he (c : ZMod q) :
      (∑ d : ZMod q,conj (if c=0 then κ d else 0)*(if c=0 then κ d else 0))=
        if c=0 then (q.totient:ℂ) else 0 := by
    by_cases hc : c=0 <;> simp [hc,character_square_sum]
  simp only [he]
  simp

/-- Exact transverse norm; q=1 is excluded because its only coordinate is zero. -/
lemma transverse_square {q : ℕ} [NeZero q] [Nontrivial (ZMod q)]
    (κ : DirichletCharacter ℂ q) :
    value (BoundaryPartialFourierDecomposition.transverse κ)
      (BoundaryPartialFourierDecomposition.transverse κ)=(q:ℂ)*(q.totient:ℂ) := by
  have he (c : ZMod q) :
      BoundaryPartialFourierDecomposition.transverse κ c 0=κ⁻¹ c := by
    by_cases hc : c=0
    · simp [BoundaryPartialFourierDecomposition.transverse,hc,MulChar.map_zero]
    · simp [BoundaryPartialFourierDecomposition.transverse,hc]
  have hd (c d : ZMod q) :
      BoundaryPartialFourierDecomposition.transverse κ c d=κ⁻¹ c := he c
  simp only [value,hd,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,←Finset.mul_sum]
  rw [character_square_sum]

lemma four_zero_square : value BoundaryFourTensorRows.zeroRow BoundaryFourTensorRows.zeroRow=2 := by
  have he (c d : ZMod 4) :
      conj (BoundaryFourTensorRows.zeroRow c d)*BoundaryFourTensorRows.zeroRow c d=
        if c=0 then (if IsUnit d then (1:ℂ) else 0) else 0 := by
    by_cases hc : c=0 <;> by_cases hd : IsUnit d <;> simp [BoundaryFourTensorRows.zeroRow,hc,hd]
  simp only [value,he,Finset.sum_ite_irrel,Finset.sum_const_zero,unit_indicator_sum]
  norm_num [show Nat.totient 4=2 by decide +kernel]

lemma four_unit_square : value BoundaryFourTensorRows.unitRow BoundaryFourTensorRows.unitRow=8 := by
  have he (c d : ZMod 4) :
      conj (BoundaryFourTensorRows.unitRow c d)*BoundaryFourTensorRows.unitRow c d=
        if IsUnit c then (1:ℂ) else 0 := by
    by_cases hc : IsUnit c <;> simp [BoundaryFourTensorRows.unitRow,hc]
  simp only [value,he,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,←Finset.mul_sum,
    unit_indicator_sum]
  norm_num [show Nat.totient 4=2 by decide +kernel]

lemma four_middle_square : value BoundaryFourTensorRows.middleRow BoundaryFourTensorRows.middleRow=2 := by
  have he (c d : ZMod 4) :
      conj (BoundaryFourTensorRows.middleRow c d)*BoundaryFourTensorRows.middleRow c d=
        if c=2 then (if IsUnit d then (1:ℂ) else 0) else 0 := by
    by_cases hc : c=2 <;> by_cases hd : IsUnit d <;> simp [BoundaryFourTensorRows.middleRow,hc,hd]
  simp only [value,he,Finset.sum_ite_irrel,Finset.sum_const_zero,unit_indicator_sum]
  norm_num [show Nat.totient 4=2 by decide +kernel]

/-- Counting-measure Gram factors under the literal CRT tensor map. -/
lemma tensor {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (K M : ZMod m→ZMod m→ℂ) (L N : ZMod n→ZMod n→ℂ) :
    let e := ZMod.chineseRemainder h
    value (fun c d=>K (e c).1 (e d).1*L (e c).2 (e d).2)
      (fun c d=>M (e c).1 (e d).1*N (e c).2 (e d).2)=value K M*value L N := by
  dsimp only
  let e := ZMod.chineseRemainder h
  have he (x : ZMod m × ZMod n) : (ZMod.chineseRemainder h) (e.symm.toEquiv x)=x :=
    (ZMod.chineseRemainder h).apply_symm_apply x
  unfold value
  rw [←Equiv.sum_comp e.symm.toEquiv]
  simp only [Fintype.sum_prod_type]
  simp_rw [←Equiv.sum_comp e.symm.toEquiv]
  simp only [he,Fintype.sum_prod_type,map_mul]
  simp only [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end DirichletWeylBound.FiniteRowScalarGram
