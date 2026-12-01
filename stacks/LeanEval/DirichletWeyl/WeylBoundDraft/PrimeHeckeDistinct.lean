module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeReduction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeDistinct
open Matrix Matrix.SpecialLinearGroup OnePoint PrimeHeckeRepresentatives
variable (p : ℕ) [Fact p.Prime]

/-- Distinct explicit determinant-p representatives have distinct integral left cosets. -/
lemma pair_unique (i j : Index p)
    (h : (matrix p i*adjoint p j).map (Int.castRingHom (ZMod p))=0) : i=j := by
  induction i using OnePoint.rec with
  | infty =>
    induction j using OnePoint.rec with
    | infty => rfl
    | coe c =>
      have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 1 1) h
      simp [matrix,adjoint] at he
  | coe b =>
    induction j using OnePoint.rec with
    | infty =>
      have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 0 0) h
      simp [matrix,adjoint] at he
    | coe c =>
      have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 0 1) h
      simp [matrix,adjoint] at he
      exact congrArg (fun x : ZMod p => (x : Index p)) (by linear_combination he)

lemma left_coset_unique (i j : Index p) (g : Mat2) (h : g*matrix p j=matrix p i) : i=j := by
  apply pair_unique p
  have hm : matrix p i*adjoint p j=(p:ℤ) • g := by
    rw [← h,Matrix.mul_assoc,matrix_adjoint,Matrix.mul_smul,Matrix.mul_one]
  rw [hm]
  ext a b
  change (((p:ℤ)*g a b : ℤ) : ZMod p)=0
  simp

lemma flip_mul (g h : PrimeHeckeRepresentatives.SL2) : PrimeHeckeRepresentatives.flip (g*h)=PrimeHeckeRepresentatives.flip h*PrimeHeckeRepresentatives.flip g := by
  apply Subtype.ext
  change !![(g*h) 1 1,(g*h) 0 1;(g*h) 1 0,(g*h) 0 0]=
    (!![h 1 1,h 0 1;h 1 0,h 0 0] : Mat2)*!![g 1 1,g 0 1;g 1 0,g 0 0]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring

/-- The computed projective permutation has the exact right action multiplication law. -/
lemma reindex_mul (g h : PrimeHeckeRepresentatives.SL2) (i : Index p) :
    reindex p (g*h) i=reindex p h (reindex p g i) := by
  change (mapGL (ZMod p) (flip (g*h))) • i=
    (mapGL (ZMod p) (flip h)) • ((mapGL (ZMod p) (flip g)) • i)
  rw [flip_mul,map_mul,mul_smul]

end DirichletWeylBound.PrimeHeckeDistinct
