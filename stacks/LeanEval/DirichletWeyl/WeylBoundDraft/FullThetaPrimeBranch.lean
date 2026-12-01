module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeDual
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeInverseNumerator

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeBranch
open OnePoint PrimeHeckeRepresentatives FullThetaPrimeDual
variable (p N : ℕ)

/-- Exact inverse-conjugation numerator on the integral physical dual coordinates. -/
def backward (v : Fin 3→ℤ) (i : Index p) : Fin 3→ℤ :=
  i.elim ![(p:ℤ)*v 0,v 1,(p:ℤ)^2*v 2]
    (fun b=>![(p:ℤ)*v 0-2*(N:ℤ)*(b.val:ℤ)*v 2,
      (p:ℤ)^2*v 1+(p:ℤ)*(b.val:ℤ)*v 0-(N:ℤ)*(b.val:ℤ)^2*v 2,v 2])

/-- Exact forward-conjugation numerator, which inverts backward after division byp². -/
def forward (v : Fin 3→ℤ) (i : Index p) : Fin 3→ℤ :=
  i.elim ![(p:ℤ)*v 0,(p:ℤ)^2*v 1,v 2]
    (fun b=>![(p:ℤ)*(v 0+2*(N:ℤ)*(b.val:ℤ)*v 2),
      v 1-(b.val:ℤ)*v 0-(N:ℤ)*(b.val:ℤ)^2*v 2,(p:ℤ)^2*v 2])

lemma clear_backward (v : Fin 3→ℤ) (i : Index p) :
    clear N (backward p N v i)=PrimeInverseNumerator.backward p (clear N v) i := by
  induction i using OnePoint.rec <;> ext j <;> fin_cases j <;>
    simp [clear,backward,PrimeInverseNumerator.backward,AffinePrimeSupport.diagonalLower,
      AffinePrimeSupport.diagonalUpper,AffinePrimeSupport.shear] <;> ring

lemma clear_forward (v : Fin 3→ℤ) (i : Index p) :
    clear N (forward p N v i)=PrimeInverseNumerator.forward p (clear N v) i := by
  induction i using OnePoint.rec <;> ext j <;> fin_cases j <;>
    simp [clear,forward,PrimeInverseNumerator.forward,PrimeNeighborReduction.numerator,
      PrimeHeckeRepresentatives.matrix,PrimeHeckeRepresentatives.adjoint,TernaryTraceZero.matrix,
      Matrix.mul_apply,Fin.sum_univ_two] <;> ring

lemma backward_smul (s : ℤ) (v : Fin 3→ℤ) (i : Index p) :
    backward p N (s • v) i=s • backward p N v i := by
  induction i using OnePoint.rec <;> ext j <;> fin_cases j <;> simp [backward] <;> ring

lemma backward_add (v w : Fin 3→ℤ) (i : Index p) :
    backward p N (v+w) i=backward p N v i+backward p N w i := by
  induction i using OnePoint.rec <;> ext j <;> fin_cases j <;> simp [backward] <;> ring

lemma forward_backward (v : Fin 3→ℤ) (i : Index p) :
    forward p N (backward p N v i) i=(p:ℤ)^2 • v := by
  induction i using OnePoint.rec <;> ext j <;> fin_cases j <;> simp [backward,forward] <;> ring

lemma backward_forward (v : Fin 3→ℤ) (i : Index p) :
    backward p N (forward p N v i) i=(p:ℤ)^2 • v := by
  induction i using OnePoint.rec <;> ext j <;> fin_cases j <;> simp [backward,forward] <;> ring

lemma quadratic_backward (v : Fin 3→ℤ) (i : Index p) :
    TernaryTraceZero.quadratic (clear N (backward p N v i))=
      (p:ℤ)^2*TernaryTraceZero.quadratic (clear N v) := by
  induction i using OnePoint.rec <;> simp [quadratic_clear,backward] <;> ring

variable [Fact p.Prime]

lemma backward_injective (i : Index p) : Function.Injective (fun v=>backward p N v i) := by
  intro v w he
  have hh:=congrArg (fun u=>forward p N u i) he
  rw [forward_backward,forward_backward] at hh
  ext j
  exact mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) (congrFun hh j)

lemma square_iff (h : p.Coprime (2*N)) (v : Fin 3→ℤ) (i : Index p) :
    PrimeSquareNeighborCount.Divisible p (clear N v) i ↔ ∀j,(p:ℤ)^2∣forward p N v i j := by
  rw [PrimeInverseNumerator.square_iff,←clear_forward]
  have h2 : IsCoprime ((p:ℤ)^2) (2:ℤ) := (h.of_dvd_right (dvd_mul_right 2 N)).cast.pow_left
  have hN : IsCoprime ((p:ℤ)^2) (2*(N:ℤ)) := by
    convert ((h.cast : IsCoprime (p:ℤ) ((2*N:ℕ):ℤ)).pow_left (m:=2)) using 1
    all_goals first | (norm_cast; done) | (push_cast; ring)
  constructor
  · intro hv j
    fin_cases j
    · exact hv 0
    · exact h2.dvd_of_dvd_mul_left (hv 1)
    · exact hN.dvd_of_dvd_mul_left (hv 2)
  · intro hv j
    fin_cases j
    · exact hv 0
    · exact dvd_mul_of_dvd_right (hv 1) _
    · exact dvd_mul_of_dvd_right (hv 2) _

lemma range_backward (h : p.Coprime (2*N)) (v : Fin 3→ℤ) (i : Index p) :
    v∈Set.range (fun w=>backward p N w i) ↔ PrimeSquareNeighborCount.Divisible p (clear N v) i := by
  constructor
  · rintro ⟨w,rfl⟩
    rw [square_iff p N h,forward_backward]
    exact fun j=>⟨w j,rfl⟩
  · intro hv
    choose w hw using (square_iff p N h v i).mp hv
    have he : forward p N v i=(p:ℤ)^2 • w := funext hw
    have hh:=congrArg (fun u=>backward p N u i) he
    rw [backward_forward,backward_smul] at hh
    refine ⟨w,?_⟩
    ext j
    exact (mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) (congrFun hh j)).symm

end DirichletWeylBound.FullThetaPrimeBranch
