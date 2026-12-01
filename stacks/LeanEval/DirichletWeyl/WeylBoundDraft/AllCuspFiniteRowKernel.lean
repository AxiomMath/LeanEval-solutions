module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspResidueEnlargement
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTopRows

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFiniteRowKernel
open Classical Matrix Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspCellCode
open AllCuspAdmissibleCells AllCuspArithmeticWeight AllCuspResidueEnlargement
open KloostermanCosets FiniteTopRows
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Literal reduction of an integral determinant-one matrix modulo the actual level. -/
def reduce (q : ℕ) : SL(2,ℤ) →* SL(2,ZMod q) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q))

/-- The exact level test and nebentypus depend only on the reduced matrix. -/
def finiteWeight (A : Matrix (Fin 2) (Fin 2) (ZMod q)) : ℂ :=
  if A 1 0=0 then (χ⁻¹ (A 1 1))^2 else 0

omit [NeZero q] in
lemma weight_eq_finite (g : SL(2,ℤ)) : weight χ g=finiteWeight χ (reduce q g).val := by
  simp only [weight,finiteWeight,reduce,Matrix.SpecialLinearGroup.map_apply_coe,
    RingHom.mapMatrix_apply,Matrix.map_apply,Int.coe_castRingHom,CongruenceSubgroup.Gamma0_mem]

/-- Actual conjugation by the two integral cusp matrices modulo q. -/
def conjugateFinite (i j : SingularCusp χ) (A : Matrix (Fin 2) (Fin 2) (ZMod q)) :=
  (reduce q (RationalCuspAtlas.matrix j.val)).val * A *
    (reduce q (RationalCuspAtlas.matrix i.val)⁻¹).val

lemma reduce_conjugate (i j : SingularCusp χ) (g : SL(2,ℤ)) :
    (reduce q (conjugate χ i j g)).val=conjugateFinite χ i j (reduce q g).val := by
  simp only [conjugate,conjugateFinite,map_mul]
  rfl

omit [NeZero q] in
lemma reduce_entry (g : SL(2,ℤ)) (i j : Fin 2) : reduce q g i j=(g i j:ZMod q) := rfl

omit [NeZero q] in
lemma reduce_translation (n : ℤ) :
    (reduce q (translation n)).val=!![(1:ZMod q),n;0,1] := by
  ext i j
  change ((translation n i j:ℤ):ZMod q)=_
  fin_cases i <;> fin_cases j <;> simp [translation]

/-- The finite periodic bottom-row kernel includes all determinant-one top rows. -/
def rowKernel (i j : SingularCusp χ) (c d : ZMod q) : ℂ :=
  ∑ p : FiniteTopRows.Row c d,finiteWeight χ (conjugateFinite χ i j !![p.val.1,p.val.2;c,d])

lemma rowKernel_nonunit (i j : SingularCusp χ) (n c d : ZMod q) (hn : ¬IsUnit n) :
    rowKernel χ i j (n*c) (n*d)=0 := by
  let := FiniteTopRows.row_isEmpty_of_nonunit n c d hn
  simp [rowKernel]

/-- Every actual top translation modulo q occurs exactly once in the full top-row fiber. -/
lemma sum_top_translation (i j : SingularCusp χ) (g : SL(2,ℤ)) :
    (∑ l : ZMod q,weight χ (conjugate χ i j (translation (l.val:ℤ)*g)))=
      rowKernel χ i j (g 1 0:ZMod q) (g 1 1:ZMod q) := by
  have hd : (g 0 0:ZMod q)*(g 1 1:ZMod q)-(g 0 1:ZMod q)*(g 1 0:ZMod q)=1 := by
    have h := congrArg (fun a : ℤ=>(a:ZMod q)) (determinant_entries g)
    simpa only [Int.cast_mul,Int.cast_sub,Int.cast_one] using h
  have H := FiniteTopRows.sum_top_rows (g 0 0:ZMod q) (g 0 1:ZMod q)
    (g 1 0:ZMod q) (g 1 1:ZMod q) hd
    (fun a b=>finiteWeight χ (conjugateFinite χ i j !![a,b;(g 1 0:ZMod q),(g 1 1:ZMod q)]))
  change _=∑ p : FiniteTopRows.Row (g 1 0:ZMod q) (g 1 1:ZMod q),
    finiteWeight χ (conjugateFinite χ i j !![p.val.1,p.val.2;(g 1 0:ZMod q),(g 1 1:ZMod q)])
  rw [←H]
  apply Finset.sum_congr rfl
  intro l hl
  rw [weight_eq_finite,reduce_conjugate,map_mul]
  congr 2
  change (reduce q (translation (l.val:ℤ))).val*(reduce q g).val=_
  rw [reduce_translation]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply,Fin.sum_univ_two,reduce_entry]

/-- The actual c-cell top-residue sum leaves only the genuine periodic bottom-row kernel. -/
lemma sum_summand_left (i j : SingularCusp χ) {c : ℕ} [NeZero c] (u : (ZMod c)ˣ) (r : ZMod q) :
    (∑ l : ZMod q,summand χ i j u l.val r.val)=
      rowKernel χ i j (c:ZMod q) ((c:ZMod q)*r+(lowerRight u:ZMod q)) := by
  have H := sum_top_translation χ i j ((cellRepresentative u).val*translation (r.val:ℤ))
  have hc : ((cellRepresentative u).val*translation (r.val:ℤ)) 1 0=(c:ℤ) := by
    have h := (translated 0 (r.val:ℤ) (cellRepresentative u)).property
    simpa only [translated,translation_eq_T_zpow,zpow_zero,one_mul] using h
  have hd : ((cellRepresentative u).val*translation (r.val:ℤ)) 1 1=
      (c:ℤ)*(r.val:ℤ)+lowerRight u := by
    have h := translated_lowerRight 0 (r.val:ℤ) (cellRepresentative u)
    change (translation 0*(cellRepresentative u).val*translation (r.val:ℤ)).val 1 1=
      (c:ℤ)*(r.val:ℤ)+lowerRight u at h
    rw [show translation 0=(1:SL(2,ℤ)) by simp [translation_eq_T_zpow],one_mul] at h
    exact h
  simpa only [summand,mul_assoc,hc,hd,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_zmod_val] using H

/-- Full finite-row formula for the actual scattering c-cell, with exact width multiplicity. -/
lemma cellSum_eq_rowKernel (i j : SingularCusp χ) (c : ℕ+) :
    (q:ℂ)^2*AllCuspFiniteCells.cellSum χ i j c=
      ((width χ j:ℂ)*(width χ i:ℂ))*∑ u : (ZMod c)ˣ,∑ r : ZMod q,
        rowKernel χ i j (c:ZMod q) ((c:ZMod q)*r+(lowerRight u:ZMod q)) := by
  rw [cellSum_full_level]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  exact sum_summand_left χ i j u r

end DirichletWeylBound.AllCuspFiniteRowKernel
