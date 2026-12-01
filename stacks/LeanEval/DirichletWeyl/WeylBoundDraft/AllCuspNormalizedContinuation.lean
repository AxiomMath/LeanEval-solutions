module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPrimitiveContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspLeadingRow
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveZeroRows
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCompactCore

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspNormalizedContinuation
open Classical Complex UpperHalfPlane AllCuspLogPackets AllCuspCellCode AllCuspFiniteRowKernel
open AllCuspPrimitiveContinuation BinaryPrimitiveZeroRows Matrix.SpecialLinearGroup
open scoped ComplexConjugate MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Exact factor removing both primitive signs, top-row multiplicity, and cusp-height dilation. -/
def factor (j : SingularCusp χ) (s : ℂ) : ℂ :=
  (width χ j:ℂ)/((2:ℂ)*q)*(width χ j:ℂ)^(-s)

/-- The actual primitive-theta continuation with its incoming cusp normalization.
Identification of its outgoing terms with the original scattering matrix is a further theorem. -/
def column (j : SingularCusp χ) (z : ℍ) (s : ℂ) : ℂ := factor χ j s*global χ j z s

lemma column_effective (j : SingularCusp χ) (g : HyperbolicQuotient.effectiveGamma0 q) (z : ℍ) (s : ℂ) :
    column χ j (g • z) s=EffectiveNebentypus.character χ g*column χ j z s := by
  unfold column
  rw [global_effective]
  ring

lemma column_eq_primitive (i j : SingularCusp χ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    column χ j z s=factor χ j s*AllCuspPrimitiveCharacter.correctedRow χ i j
      ((RationalCuspAtlas.matrix i.val)⁻¹ • z) s := by
  rw [column,global_eq_reference χ i j,corrected_eq_primitive χ i j _ hs]

lemma analyticAt_factor (j : SingularCusp χ) (s : ℂ) : AnalyticAt ℂ (factor χ j) s := by
  have hw : (width χ j:ℂ)≠0 := by exact_mod_cast (width χ j).ne_zero
  exact analyticAt_const.mul ((differentiable_id.neg.const_cpow (Or.inl hw)).analyticAt s)

lemma analyticAt_column (j : SingularCusp χ) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re) (hsHalf : s≠1/2) (hsOne : s≠1) : AnalyticAt ℂ (column χ j z) s :=
  (analyticAt_factor χ j s).mul (analyticAt_global χ j z hs hsHalf hsOne)

/-- The literal primitive zero-row subseries, with unchanged original coefficients and both signs. -/
def incoming (i j : SingularCusp χ) (z : ℍ) (s : ℂ) : ℂ :=
  zeroHeight (fun c d : ℤ=>conj (rowKernel χ i j (c:ZMod q) (d:ZMod q))) z s

lemma incoming_eq (i j : SingularCusp χ) (z : ℍ) (s : ℂ) :
    incoming χ i j z s=2*conj (rowKernel χ i j 0 1)*(z.im:ℂ)^s := by
  have hm : rowKernel χ i j 0 (-1)=rowKernel χ i j 0 1 := by
    simpa only [neg_zero] using AllCuspFiniteRowParity.row_even χ i j 0 1
  unfold incoming
  rw [zeroHeight_eq]
  simp only [Int.cast_zero,Int.cast_one,Int.cast_neg,hm]
  ring

lemma incoming_width (i j : SingularCusp χ) (z : ℍ) (s : ℂ) :
    (width χ i:ℂ)*incoming χ i j z s=
      (if i=j then 2*(q:ℂ) else 0)*(z.im:ℂ)^s := by
  have h := congrArg conj (AllCuspLeadingRow.rowKernel_zero_one χ i j)
  have hw : conj (width χ i:ℂ)=(width χ i:ℂ) := map_natCast (starRingEnd ℂ) _
  have hq : conj (q:ℂ)=(q:ℂ) := map_natCast (starRingEnd ℂ) _
  rw [map_mul,hw] at h
  rw [incoming_eq]
  by_cases hij : i=j
  · rw [ite_eq_left hij,hq] at h
    rw [ite_eq_left hij]
    calc
      _=2*((width χ i:ℂ)*conj (rowKernel χ i j 0 1))*(z.im:ℂ)^s := by ring
      _=_ := by rw [h]
  · rw [ite_eq_right hij,map_zero] at h
    rw [ite_eq_right hij]
    calc
      _=2*((width χ i:ℂ)*conj (rowKernel χ i j 0 1))*(z.im:ℂ)^s := by ring
      _=_ := by rw [h];ring

lemma dilation_im (i : SingularCusp χ) (z : ℍ) :
    (mapGL ℝ (CuspScaling.dilation q (RationalCuspAtlas.matrix i.val)) • z).im=
      (width χ i:ℝ)*z.im := by
  have h := CuspCompactCore.dilation_inverse_im (q:=q) (RationalCuspAtlas.matrix i.val)
    (mapGL ℝ (CuspScaling.dilation q (RationalCuspAtlas.matrix i.val)) • z)
  rw [map_inv,inv_smul_smul] at h
  have hw : (CuspWidthArithmetic.width q (RationalCuspAtlas.matrix i.val):ℝ)≠0 :=
    (Nat.cast_pos.mpr (CuspWidthArithmetic.width_pos q _)).ne'
  change _=(CuspWidthArithmetic.width q (RationalCuspAtlas.matrix i.val):ℝ)*z.im
  exact ((eq_div_iff hw).mp h).symm.trans (mul_comm _ _)

/-- The true normalized incoming contribution is exactly delta(i,j)*Im(z)^s. -/
lemma normalized_incoming (i j : SingularCusp χ) (z : ℍ) (s : ℂ) :
    factor χ j s*incoming χ i j
      (mapGL ℝ (CuspScaling.dilation q (RationalCuspAtlas.matrix i.val)) • z) s=
      (if i=j then (1:ℂ) else 0)*(z.im:ℂ)^s := by
  have hi : (width χ i:ℂ)≠0 := by exact_mod_cast (width χ i).ne_zero
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have h := incoming_width χ i j
    (mapGL ℝ (CuspScaling.dilation q (RationalCuspAtlas.matrix i.val)) • z) s
  rw [dilation_im,Complex.ofReal_mul] at h
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl] at h ⊢
    rw [Complex.mul_cpow_ofReal_nonneg (show 0≤(width χ i:ℝ) by positivity) z.im_pos.le] at h
    simp only [Complex.ofReal_natCast] at h
    unfold factor
    rw [Complex.cpow_neg]
    have hp : (width χ i:ℂ)^s≠0 := Complex.cpow_ne_zero_iff.mpr (.inl hi)
    field_simp
    linear_combination h
  · rw [ite_eq_right hij,zero_mul] at h ⊢
    have hz := (mul_eq_zero.mp h).resolve_left hi
    rw [hz,mul_zero]

end DirichletWeylBound.AllCuspNormalizedContinuation
