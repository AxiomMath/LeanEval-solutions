module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaInversion
public import Mathlib.Analysis.Fourier.ZMod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryFiniteFourier
open Complex BinaryThetaInversion AddChar

variable (q : ℕ) [NeZero q]

lemma sum_character (t : ZMod q) :
    (∑ a : Fin q,ZMod.stdAddChar (t*(a.val:ZMod q)))=if t=0 then (q:ℂ) else 0 := by
  classical
  have h : (∑ a : ZMod q,ZMod.stdAddChar (t*a))=if t=0 then (q:ℂ) else 0 := by
    by_cases ht : t=0
    · simp [ht]
    · simp only [ite_eq_right ht]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q ht)
  have he (a : Fin q) : ZMod.finEquiv q a=(a.val:ZMod q) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact (ZMod.natCast_zmod_val (show ZMod (n+1) from a)).symm
  calc
    _ = ∑ a : ZMod q,ZMod.stdAddChar (t*a) :=
      Fintype.sum_equiv (ZMod.finEquiv q).toEquiv _ _ (fun a=>by change ZMod.stdAddChar (t*(a.val:ZMod q))=ZMod.stdAddChar (t*ZMod.finEquiv q a);rw [he])
    _ = _ := h

omit [NeZero q] in
lemma residue_eq {a b : Fin q} : (a.val:ZMod q)=(b.val:ZMod q) ↔ a=b := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt a.isLt,ZMod.val_natCast_of_lt b.isLt,Fin.val_inj] using hv
  · rintro rfl;rfl

lemma phase_orthogonality (a c : Fin 2→Fin q) :
    (∑ b : Fin 2→Fin q,
      ZMod.stdAddChar ((b 0).val*(a 1).val-(b 1).val*(a 0).val:ZMod q)*
      ZMod.stdAddChar ((c 0).val*(b 1).val-(c 1).val*(b 0).val:ZMod q))=
      if a=c then (q:ℂ)^2 else 0 := by
  classical
  have he (b : Fin 2→Fin q) :
      ZMod.stdAddChar ((b 0).val*(a 1).val-(b 1).val*(a 0).val:ZMod q)*
      ZMod.stdAddChar ((c 0).val*(b 1).val-(c 1).val*(b 0).val:ZMod q)=
      ZMod.stdAddChar (((a 1).val-(c 1).val)*(b 0).val:ZMod q)*
      ZMod.stdAddChar (((c 0).val-(a 0).val)*(b 1).val:ZMod q) := by
    rw [←map_add_eq_mul,←map_add_eq_mul]
    congr 1
    ring
  simp_rw [he]
  rw [←Equiv.sum_comp (finTwoArrowEquiv (Fin q)).symm]
  simp only [finTwoArrowEquiv_symm_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  rw [Fintype.sum_prod_type]
  simp only [←Finset.mul_sum,←Finset.sum_mul,sum_character,sub_eq_zero,residue_eq]
  by_cases h0 : c 0=a 0 <;> by_cases h1 : a 1=c 1
  · have hac : a=c := by funext i;fin_cases i;exact h0.symm;exact h1
    simp [h0,hac,pow_two]
  · have hac : a≠c := by intro h;exact h1 (congrFun h 1)
    simp [h0,h1,hac]
  · have hac : a≠c := by intro h;exact h0 (congrFun h 0).symm
    simp [h0,h1,hac]
  · have hac : a≠c := by intro h;exact h0 (congrFun h 0).symm
    simp [h0,h1,hac]

/-- The actual symplectic finite transform squares to q², with no hidden reflection. -/
lemma transform_twice (A : (Fin 2→Fin q)→ℂ) : transform q (transform q A)=(q:ℂ)^2 • A := by
  classical
  funext c
  simp only [transform,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,←Finset.mul_sum,phase_orthogonality]
  simp [mul_comm]

end DirichletWeylBound.BinaryFiniteFourier
