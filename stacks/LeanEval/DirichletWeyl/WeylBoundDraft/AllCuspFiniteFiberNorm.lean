module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteBorelMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspLeadingRow
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteWeightAction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFiniteFiberNorm
open Classical Complex Matrix Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspCellCode
open AllCuspAdmissibleCells AllCuspFiniteRowKernel AllCuspLeadingRow AllCuspArithmeticWeight KloostermanCosets
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Top translations enumerate the literal finite fiber without an integral lift of its matrix. -/
lemma sum_translation {E : Type*} [AddCommMonoid E]
    (F : Matrix (Fin 2) (Fin 2) (ZMod q)→E) (g : SL(2,ZMod q)) :
    (∑ l : ZMod q,F (reduce q (translation l.val)*g).val)=
      ∑ p : FiniteTopRows.Row (g 1 0) (g 1 1),F !![p.val.1,p.val.2;g 1 0,g 1 1] := by
  have hd : g 0 0*g 1 1-g 0 1*g 1 0=1 := by
    simpa only [Matrix.det_fin_two] using g.property
  rw [←FiniteTopRows.sum_top_rows (g 0 0) (g 0 1) (g 1 0) (g 1 1) hd (fun a b=>F !![a,b;g 1 0,g 1 1])]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  rw [Matrix.SpecialLinearGroup.coe_mul,reduce_translation]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

/-- The same actual cusp conjugation, now at a finite determinant-one matrix. -/
def conjugated (j : SingularCusp χ) (g : SL(2,ZMod q)) : SL(2,ZMod q) :=
  reduce q (RationalCuspAtlas.matrix j.val)*g*reduce q (RationalCuspAtlas.matrix j.val)⁻¹

lemma conjugated_val (j : SingularCusp χ) (g : SL(2,ZMod q)) :
    (conjugated χ j g).val=conjugateFinite χ j j g.val := rfl

lemma weight_translate (j : SingularCusp χ) (g : SL(2,ZMod q))
    (hg : conjugated χ j g 1 0=0) (l : ZMod q) :
    finiteWeight χ (conjugateFinite χ j j (reduce q (translation l.val)*g).val)=
      weight χ (conjugate χ j j (translation l.val))*(χ⁻¹ (conjugated χ j g 1 1))^2 := by
  have he : conjugated χ j (reduce q (translation l.val)*g)=
      reduce q (conjugate χ j j (translation l.val))*conjugated χ j g := by
    simp only [conjugated,conjugate,map_mul,map_inv]
    group
  rw [←conjugated_val,he,Matrix.SpecialLinearGroup.coe_mul,
    AllCuspFiniteWeightAction.finiteWeight_right χ _ hg,←weight_eq_finite]

lemma base_value (j : SingularCusp χ) :
    rowKernel χ j j 0 1=(q:ℂ)/(width χ j:ℂ) := by
  have h := rowKernel_zero_one χ j j
  rw [ite_eq_left rfl] at h
  exact (eq_div_iff (by exact_mod_cast (width χ j).ne_zero)).mpr (by simpa [mul_comm] using h)

lemma base_sum (j : SingularCusp χ) :
    (∑ l : ZMod q,weight χ (conjugate χ j j (translation l.val)))=(q:ℂ)/(width χ j:ℂ) := by
  have h := sum_top_translation χ j j (1:SL(2,ℤ))
  simpa only [mul_one,Matrix.SpecialLinearGroup.coe_one,Matrix.one_apply,Fin.isValue,
    one_ne_zero,ite_false,ite_true,Int.cast_zero,Int.cast_one,base_value] using h

lemma translation_real (j : SingularCusp χ) (l : ZMod q) :
    weight χ (conjugate χ j j (translation l.val))=
      (‖weight χ (conjugate χ j j (translation l.val))‖:ℂ) := by
  rw [weight_translation_self]
  split_ifs <;> simp

lemma norm_base_sum (j : SingularCusp χ) :
    (∑ l : ZMod q,‖weight χ (conjugate χ j j (translation l.val))‖)=
      (q:ℝ)/(width χ j:ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  simpa only [←translation_real] using base_sum χ j

lemma fiber_value (j : SingularCusp χ) (g : SL(2,ZMod q))
    (hg : conjugated χ j g 1 0=0) :
    rowKernel χ j j (g 1 0) (g 1 1)=
      (q:ℂ)/(width χ j:ℂ)*(χ⁻¹ (conjugated χ j g 1 1))^2 := by
  unfold rowKernel
  rw [←sum_translation (fun M=>finiteWeight χ (conjugateFinite χ j j M)) g]
  simp_rw [weight_translate χ j g hg]
  rw [←Finset.sum_mul,base_sum]

lemma fiber_norm (j : SingularCusp χ) (g : SL(2,ZMod q))
    (hg : conjugated χ j g 1 0=0) :
    ‖rowKernel χ j j (g 1 0) (g 1 1)‖=(q:ℝ)/(width χ j:ℝ) := by
  rw [fiber_value χ j g hg,norm_mul,norm_div,Complex.norm_natCast,
    show ‖(width χ j:ℂ)‖=(width χ j:ℝ) from Complex.norm_natCast _]
  change _*‖χ⁻¹ (FiniteBorelMass.lowerUnit (conjugated χ j g) hg) ^ 2‖=_
  rw [norm_pow,DirichletCharacter.unit_norm_eq_one,one_pow,mul_one]

lemma fiber_sum_norm (j : SingularCusp χ) (g : SL(2,ZMod q))
    (hg : conjugated χ j g 1 0=0) :
    (∑ p : FiniteTopRows.Row (g 1 0) (g 1 1),
      ‖finiteWeight χ (conjugateFinite χ j j !![p.val.1,p.val.2;g 1 0,g 1 1])‖)=
      (q:ℝ)/(width χ j:ℝ) := by
  rw [←sum_translation (fun M=>‖finiteWeight χ (conjugateFinite χ j j M)‖) g]
  simp_rw [weight_translate χ j g hg,norm_mul]
  have hn : ‖(χ⁻¹ (conjugated χ j g 1 1))^2‖=1 := by
    change ‖χ⁻¹ (FiniteBorelMass.lowerUnit (conjugated χ j g) hg)^2‖=1
    rw [norm_pow,DirichletCharacter.unit_norm_eq_one,one_pow]
  simp only [hn,mul_one]
  exact norm_base_sum χ j

/-- Singularity prevents cancellation inside every original determinant-one top-row fiber. -/
lemma norm_eq_sum (j : SingularCusp χ) (c d : ZMod q) :
    ‖rowKernel χ j j c d‖=
      ∑ p : FiniteTopRows.Row c d,
        ‖finiteWeight χ (conjugateFinite χ j j !![p.val.1,p.val.2;c,d])‖ := by
  by_cases h : ∃ p : FiniteTopRows.Row c d,
      finiteWeight χ (conjugateFinite χ j j !![p.val.1,p.val.2;c,d])≠0
  · obtain ⟨p,hp⟩ := h
    let g : SL(2,ZMod q) := ⟨!![p.val.1,p.val.2;c,d],by
      rw [Matrix.det_fin_two]; exact p.property⟩
    have hg : conjugated χ j g 1 0=0 := by
      by_contra hn
      apply hp
      exact ite_eq_right hn
    exact (fiber_norm χ j g hg).trans (fiber_sum_norm χ j g hg).symm
  · push Not at h
    simp only [rowKernel,h,Finset.sum_const_zero,norm_zero]

lemma norm_of_ne_zero (j : SingularCusp χ) (c d : ZMod q)
    (h : rowKernel χ j j c d≠0) :
    ‖rowKernel χ j j c d‖=(q:ℝ)/(width χ j:ℝ) := by
  obtain ⟨p,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  let g : SL(2,ZMod q) := ⟨!![p.val.1,p.val.2;c,d],by
    rw [Matrix.det_fin_two]; exact p.property⟩
  have hg : conjugated χ j g 1 0=0 := by
    by_contra hn
    apply hp
    exact ite_eq_right hn
  exact fiber_norm χ j g hg

end DirichletWeylBound.AllCuspFiniteFiberNorm
