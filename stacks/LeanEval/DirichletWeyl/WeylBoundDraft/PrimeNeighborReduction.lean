module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeRepresentatives
public import LeanEval.DirichletWeyl.WeylBoundDraft.TraceZeroInvariantLines

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PrimeNeighborReduction
open Matrix OnePoint PrimeHeckeRepresentatives TraceZeroInvariantLines
variable (p : ℕ) [Fact p.Prime]

/-- Reduction of the actual integral trace-zero coordinates. -/
def reduce (v : Fin 3→ℤ) : Fin 3→ZMod p := fun j=>(v j : ZMod p)

/-- The kernel convention forced by the existing upper-triangular Hecke representatives. -/
def line : Index p ≃ Line (ZMod p) :=
  (Equiv.optionCongr (Equiv.neg (ZMod p))).trans chart

lemma line_infty : line p ∞=chart (∞ : OnePoint (ZMod p)) := rfl
lemma line_coe (b : ZMod p) : line p (b : Index p)=chart ((-b : ZMod p) : OnePoint (ZMod p)) := rfl

lemma matrix_mod_infty : (matrix p ∞).map (Int.castRingHom (ZMod p))=!![0,0;0,1] := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [matrix]

lemma matrix_mod_coe (b : ZMod p) :
    (matrix p (b : Index p)).map (Int.castRingHom (ZMod p))=!![1,b;0,0] := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [matrix]

lemma mem_line_kernel (i : Index p) (w : Fin 2→ZMod p) :
    w∈(line p i).val ↔ (matrix p i).map (Int.castRingHom (ZMod p)) *ᵥ w=0 := by
  induction i using OnePoint.rec with
  | infty =>
    rw [line_infty,mem_infty,matrix_mod_infty]
    constructor
    · intro h
      ext j
      fin_cases j <;> simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,
        Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_zero',Matrix.cons_val_succ',Pi.zero_apply,
        zero_mul,one_mul,zero_add,h]
    · intro h
      have hh:=congrFun h 1
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hh
  | coe b =>
    rw [line_coe,mem_coe,matrix_mod_coe]
    constructor
    · intro h
      ext j
      fin_cases j <;>
        simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,
          Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_zero',Matrix.cons_val_succ',Pi.zero_apply,
          zero_mul,one_mul,zero_add]
      linear_combination h
    · intro h
      have hh:=congrFun h 0
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,
        Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.zero_apply,
        one_mul] at hh
      linear_combination hh

/-- The literal integral numerator of g X g⁻¹, before division by det(g)=p. -/
def numerator (v : Fin 3→ℤ) (i : Index p) : Mat2 :=
  matrix p i*TernaryTraceZero.matrix v*adjoint p i

lemma numerator_infty (v : Fin 3→ℤ) : numerator p v ∞=
    !![(p:ℤ)*v 0,(p:ℤ)^2*v 1;v 2,-(p:ℤ)*v 0] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [numerator,matrix,adjoint,TernaryTraceZero.matrix,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

lemma numerator_coe (v : Fin 3→ℤ) (b : ZMod p) : numerator p v (b : Index p)=
    !![(p:ℤ)*(v 0+(b.val:ℤ)*v 2),v 1-2*v 0*(b.val:ℤ)-v 2*(b.val:ℤ)^2;
      (p:ℤ)^2*v 2,-(p:ℤ)*(v 0+(b.val:ℤ)*v 2)] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [numerator,matrix,adjoint,TernaryTraceZero.matrix,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

/-- Divisibility of every entry, equivalently integrality of the actual rational conjugate. -/
def Divisible (v : Fin 3→ℤ) (i : Index p) : Prop := ∀ j k,(p:ℤ)∣numerator p v i j k

lemma divisible_infty (v : Fin 3→ℤ) : Divisible p v ∞ ↔ (p:ℤ)∣v 2 := by
  simp [Divisible,numerator_infty,Fin.forall_fin_two,pow_two,mul_assoc]

lemma divisible_coe (v : Fin 3→ℤ) (b : ZMod p) : Divisible p v (b : Index p) ↔
    (p:ℤ)∣v 1-2*v 0*(b.val:ℤ)-v 2*(b.val:ℤ)^2 := by
  simp [Divisible,numerator_coe,Fin.forall_fin_two,pow_two,mul_assoc]

lemma divisible_iff_invariant (v : Fin 3→ℤ) (i : Index p) :
    Divisible p v i ↔ Invariant (reduce p v) (line p i) := by
  induction i using OnePoint.rec with
  | infty =>
    rw [divisible_infty,line_infty,invariant_infty]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm
  | coe b =>
    rw [divisible_coe,line_coe,invariant_coe,←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast,
      ZMod.natCast_zmod_val,reduce]
    constructor <;> intro h <;> linear_combination -h

/-- Actual source-neighbor integrality indices biject with actual invariant lines. -/
def neighborEquiv (v : Fin 3→ℤ) :
    {i : Index p // Divisible p v i} ≃ {L : Line (ZMod p) // Invariant (reduce p v) L} :=
  (line p).subtypeEquiv (divisible_iff_invariant p v)

end DirichletWeylBound.PrimeNeighborReduction
