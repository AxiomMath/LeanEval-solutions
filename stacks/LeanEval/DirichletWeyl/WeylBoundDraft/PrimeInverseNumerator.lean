module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeSquareNeighborCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePrimeSupport

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PrimeInverseNumerator
open Matrix OnePoint PrimeHeckeRepresentatives PrimeNeighborReduction TernaryTraceZero
open AffinePrimeSupport
variable (p : ℕ) [Fact p.Prime]

/-- Integer coordinates of g X adj(g), using the exact existing source representative. -/
def forward (v : Fin 3→ℤ) (i : Index p) : Fin 3→ℤ :=
  ![numerator p v i 0 0,numerator p v i 0 1,numerator p v i 1 0]

/-- Literal integer coordinates of adj(g) X g = p*g⁻¹ X g. -/
def backward (v : Fin 3→ℤ) (i : Index p) : Fin 3→ℤ :=
  i.elim (diagonalLower p v) (fun b=>shear (b.val:ℤ) (diagonalUpper p v))

lemma matrix_backward (v : Fin 3→ℤ) (i : Index p) :
    TernaryTraceZero.matrix (backward p v i)=adjoint p i*TernaryTraceZero.matrix v*PrimeHeckeRepresentatives.matrix p i := by
  induction i using OnePoint.rec <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [backward,diagonalLower,diagonalUpper,shear,adjoint,PrimeHeckeRepresentatives.matrix,TernaryTraceZero.matrix,
      Matrix.mul_apply,Fin.sum_univ_two] <;> ring

lemma matrix_forward (v : Fin 3→ℤ) (i : Index p) :
    TernaryTraceZero.matrix (forward p v i)=numerator p v i := by
  induction i using OnePoint.rec <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [forward,numerator_infty,numerator_coe,TernaryTraceZero.matrix]

lemma forward_backward (v : Fin 3→ℤ) (i : Index p) :
    forward p (backward p v i) i=(p:ℤ)^2 • v := by
  induction i using OnePoint.rec <;> ext j <;> fin_cases j <;>
    simp [forward,backward,numerator_infty,numerator_coe,diagonalLower,diagonalUpper,shear] <;> ring

lemma backward_forward (v : Fin 3→ℤ) (i : Index p) :
    backward p (forward p v i) i=(p:ℤ)^2 • v := by
  induction i using OnePoint.rec <;> ext j <;> fin_cases j <;>
    simp [forward,backward,numerator_infty,numerator_coe,diagonalLower,diagonalUpper,shear] <;> ring

omit [Fact p.Prime] in
lemma backward_smul (s : ℤ) (v : Fin 3→ℤ) (i : Index p) :
    backward p (s • v) i=s • backward p v i := by
  induction i using OnePoint.rec <;> ext j <;> fin_cases j <;>
    simp [backward,diagonalLower,diagonalUpper,shear] <;> ring

lemma backward_injective (i : Index p) : Function.Injective (fun v=>backward p v i) := by
  intro v w h
  have hh:=congrArg (fun u=>forward p u i) h
  rw [forward_backward,forward_backward] at hh
  funext j
  exact mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) (congrFun hh j)

lemma square_iff (v : Fin 3→ℤ) (i : Index p) :
    PrimeSquareNeighborCount.Divisible p v i ↔ ∀ j,(p:ℤ)^2∣forward p v i j := by
  constructor
  · intro h j
    fin_cases j
    · exact h 0 0
    · exact h 0 1
    · exact h 1 0
  · intro h j k
    rw [←matrix_forward]
    fin_cases j <;> fin_cases k
    · exact h 0
    · exact h 1
    · exact h 2
    · exact dvd_neg.mpr (h 0)

lemma range_backward (v : Fin 3→ℤ) (i : Index p) :
    v∈Set.range (fun w=>backward p w i) ↔ PrimeSquareNeighborCount.Divisible p v i := by
  constructor
  · rintro ⟨w,rfl⟩
    rw [square_iff,forward_backward]
    exact fun j=>⟨w j,rfl⟩
  · intro h
    choose w hw using (square_iff p v i).mp h
    have he : forward p v i=(p:ℤ)^2 • w := funext hw
    have hh:=congrArg (fun u=>backward p u i) he
    rw [backward_forward,backward_smul] at hh
    refine ⟨w,?_⟩
    funext j
    exact (mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) (congrFun hh j)).symm

omit [Fact p.Prime] in
lemma supported_backward {N : ℕ} (h : p.Coprime (2*N)) (r : ZMod (2*N))
    (v : Fin 3→ℤ) (i : Index p) :
    Supported N (residuePerm p h r) (backward p v i) ↔ Supported N r v := by
  induction i using OnePoint.rec with
  | infty => exact supported_diagonalLower p h r v
  | coe b =>
    change Supported N (residuePerm p h r) (shear (b.val:ℤ) (diagonalUpper p v)) ↔ _
    rw [supported_shear_iff,supported_diagonalUpper]

/-- The lattice numerator is exactly p times the true rational inverse-conjugation action. -/
lemma rational_backward (v : Fin 3→ℤ) (i : Index p) :
    (fun j=>(backward p v i j:ℚ))=(p:ℚ) •
      TernaryGeneralLinearAction.action (PrimeNeighborIntegrality.gl p i)⁻¹ (fun j=>(v j:ℚ)) := by
  have hp:=PrimeNeighborIntegrality.prime_ne_zero p
  induction i using OnePoint.rec <;> ext j <;> fin_cases j <;>
    simp [backward,diagonalLower,diagonalUpper,shear,TernaryGeneralLinearAction.action,
      PrimeNeighborIntegrality.gl,PrimeHeckeRepresentatives.matrix,adjoint,TernaryTraceZero.matrix,
      Matrix.mul_apply,Fin.sum_univ_two,hp,mul_assoc,mul_comm]
  all_goals field_simp
  all_goals ring

end DirichletWeylBound.PrimeInverseNumerator
