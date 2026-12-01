module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeNeighborReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryGeneralLinearAction

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PrimeNeighborIntegrality
open Matrix OnePoint PrimeHeckeRepresentatives PrimeNeighborReduction
open scoped MatrixGroups
variable (p : ℕ) [Fact p.Prime]

abbrev MatQ := Matrix (Fin 2) (Fin 2) ℚ

lemma prime_ne_zero : (p : ℚ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

lemma inverse_left (i : Index p) :
    ((p:ℚ)⁻¹ • (adjoint p i).map (Int.castRingHom ℚ)) *
      (matrix p i).map (Int.castRingHom ℚ)=1 := by
  have hp:=prime_ne_zero p
  induction i using OnePoint.rec <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [matrix,adjoint,Matrix.mul_apply,Fin.sum_univ_two,hp,mul_comm,mul_left_comm]

lemma inverse_right (i : Index p) :
    (matrix p i).map (Int.castRingHom ℚ) *
      ((p:ℚ)⁻¹ • (adjoint p i).map (Int.castRingHom ℚ))=1 := by
  have hp:=prime_ne_zero p
  induction i using OnePoint.rec <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [matrix,adjoint,Matrix.mul_apply,Fin.sum_univ_two,hp]
  ring

/-- The literal existing source representative as a rational general-linear matrix. -/
def gl (i : Index p) : GL (Fin 2) ℚ :=
  ⟨(matrix p i).map (Int.castRingHom ℚ),
    (p:ℚ)⁻¹ • (adjoint p i).map (Int.castRingHom ℚ),inverse_right p i,inverse_left p i⟩

lemma gl_val (i : Index p) : (gl p i).val=(matrix p i).map (Int.castRingHom ℚ) := rfl
lemma gl_inv_val (i : Index p) : ((gl p i)⁻¹).val=
    (p:ℚ)⁻¹ • (adjoint p i).map (Int.castRingHom ℚ) := rfl

/-- The actual conjugation representation on rational trace-zero coordinates. -/
def conjugate (v : Fin 3→ℤ) (i : Index p) : Fin 3→ℚ :=
  TernaryGeneralLinearAction.action (gl p i) (fun j=>(v j:ℚ))

lemma conjugate_infty (v : Fin 3→ℤ) : conjugate p v ∞=
    ![(v 0:ℚ),(p:ℚ)*(v 1:ℚ),(v 2:ℚ)/(p:ℚ)] := by
  have hp:=prime_ne_zero p
  ext j
  fin_cases j <;>
    simp [conjugate,TernaryGeneralLinearAction.action,gl,TernaryTraceZero.matrix,
      matrix,adjoint,Matrix.mul_apply,Fin.sum_univ_two,hp,div_eq_mul_inv,mul_assoc,mul_comm]

lemma conjugate_coe (v : Fin 3→ℤ) (b : ZMod p) : conjugate p v (b : Index p)=
    ![((v 0+(b.val:ℤ)*v 2 : ℤ):ℚ),
      ((v 1-2*v 0*(b.val:ℤ)-v 2*(b.val:ℤ)^2 : ℤ):ℚ)/(p:ℚ),
      ((p:ℤ)*v 2 : ℤ)] := by
  have hp:=prime_ne_zero p
  ext j
  fin_cases j <;>
    simp [conjugate,TernaryGeneralLinearAction.action,gl,TernaryTraceZero.matrix,
      matrix,adjoint,Matrix.mul_apply,Fin.sum_univ_two,hp,div_eq_mul_inv,mul_assoc,mul_comm]
  ring

/-- Genuine rational conjugation lands back in the integral trace-zero space. -/
def Integral (v : Fin 3→ℤ) (i : Index p) : Prop :=
  ∃ w : Fin 3→ℤ,conjugate p v i=fun j=>(w j:ℚ)

lemma quotient_integral (a : ℤ) : (∃ z : ℤ,(a:ℚ)/(p:ℚ)=z) ↔ (p:ℤ)∣a := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    have hh:=(div_eq_iff (prime_ne_zero p)).mp hz
    exact_mod_cast (hh.trans (mul_comm _ _))
  · rintro ⟨z,rfl⟩
    exact ⟨z,by simp [prime_ne_zero p]⟩

lemma integral_infty (v : Fin 3→ℤ) : Integral p v ∞ ↔ (p:ℤ)∣v 2 := by
  rw [Integral,conjugate_infty]
  constructor
  · rintro ⟨w,hw⟩
    apply (quotient_integral p _).mp
    exact ⟨w 2,congrFun hw 2⟩
  · intro h
    obtain ⟨z,hz⟩:=(quotient_integral p _).mpr h
    refine ⟨![v 0,(p:ℤ)*v 1,z],?_⟩
    ext j
    fin_cases j <;> simp [hz]

lemma integral_coe (v : Fin 3→ℤ) (b : ZMod p) : Integral p v (b : Index p) ↔
    (p:ℤ)∣v 1-2*v 0*(b.val:ℤ)-v 2*(b.val:ℤ)^2 := by
  rw [Integral,conjugate_coe]
  constructor
  · rintro ⟨w,hw⟩
    apply (quotient_integral p _).mp
    exact ⟨w 1,congrFun hw 1⟩
  · intro h
    obtain ⟨z,hz⟩:=(quotient_integral p _).mpr h
    refine ⟨![v 0+(b.val:ℤ)*v 2,z,(p:ℤ)*v 2],?_⟩
    ext j
    fin_cases j
    · simp
    · simpa using hz
    · simp

lemma integral_iff_divisible (v : Fin 3→ℤ) (i : Index p) : Integral p v i ↔ Divisible p v i := by
  induction i using OnePoint.rec with
  | infty => rw [integral_infty,divisible_infty]
  | coe b => rw [integral_coe,divisible_coe]

lemma integral_iff_invariant (v : Fin 3→ℤ) (i : Index p) :
    Integral p v i ↔ TraceZeroInvariantLines.Invariant (reduce p v) (line p i) :=
  (integral_iff_divisible p v i).trans (divisible_iff_invariant p v i)

/-- A genuine bijection of rational-integrality neighbors and invariant rank-one subspaces. -/
def integralEquiv (v : Fin 3→ℤ) :
    {i : Index p // Integral p v i} ≃
      {L : TraceZeroInvariantLines.Line (ZMod p) // TraceZeroInvariantLines.Invariant (reduce p v) L} :=
  (line p).subtypeEquiv (integral_iff_invariant p v)

end DirichletWeylBound.PrimeNeighborIntegrality
