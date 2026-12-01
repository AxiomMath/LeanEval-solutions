module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeCovariance
open Matrix Matrix.SpecialLinearGroup OnePoint PrimeHeckeRepresentatives PrimeHeckeReduction
open CongruenceSubgroup
open scoped MatrixGroups
variable {p q : ℕ}

lemma lower_left (i : Index p) : matrix p i 1 0=0 := by
  induction i using OnePoint.rec <;> simp [matrix]

lemma diagonal_product (i : Index p) : matrix p i 0 0*matrix p i 1 1=(p:ℤ) := by
  induction i using OnePoint.rec <;> simp [matrix]

lemma diagonal_unit (hpq : p.Coprime q) (i : Index p) (j : Fin 2) :
    IsUnit (matrix p i j j : ZMod q) := by
  have hp := (ZMod.isUnit_iff_coprime p q).mpr hpq
  induction i using OnePoint.rec <;> fin_cases j <;> simp [matrix,hp]

variable (p) [Fact p.Prime] (hpq : p.Coprime q)

include hpq in
/-- The actual integral correction stays in the original congruence subgroup. -/
lemma gamma_mem (g : Gamma0 q) (i : Index p) : gamma p g.val i ∈ Gamma0 q := by
  apply Gamma0_mem.mpr
  have h := congrArg (fun M : Mat2 => (M 1 0 : ZMod q)) (gamma_factorization p g.val i)
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul,lower_left,
    Int.cast_zero,mul_zero,add_zero,Gamma0_mem.mp g.property] at h
  exact (diagonal_unit hpq (reindex p g.val i) 0).mul_right_cancel (by simpa using h)

/-- The Gamma0 correction is the computed matrix, with its membership proved. -/
def gamma0 (g : Gamma0 q) (i : Index p) : Gamma0 q :=
  ⟨gamma p g.val i,gamma_mem p hpq g i⟩

/-- The exact diagonal congruence which fixes the character convention. -/
lemma character_argument (g : Gamma0 q) (i : Index p) :
    (matrix p i 0 0 : ZMod q)*((gamma0 p hpq g i).val 1 1 : ZMod q)=
      (g.val 1 1 : ZMod q)*(matrix p (reindex p g.val i) 0 0 : ZMod q) := by
  have h := congrArg (fun M : Mat2 => (M 1 1 : ZMod q)) (gamma_factorization p g.val i)
  have hc := Gamma0_mem.mp (gamma0 p hpq g i).property
  change ((gamma p g.val i) 1 0 : ZMod q)=0 at hc
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul,lower_left,
    zero_mul,zero_add,hc] at h
  have hi := congrArg (fun n : ℤ => (n : ZMod q)) (diagonal_product i)
  have hj := congrArg (fun n : ℤ => (n : ZMod q)) (diagonal_product (reindex p g.val i))
  simp only [Int.cast_mul] at hi hj
  apply (diagonal_unit hpq (reindex p g.val i) 1).mul_right_cancel
  change ((matrix p i 0 0 : ZMod q)*((gamma p g.val i) 1 1 : ZMod q))*
    (matrix p (reindex p g.val i) 1 1 : ZMod q)=_
  calc
    _ = (matrix p i 0 0 : ZMod q)*
        (((gamma p g.val i) 1 1 : ZMod q)*(matrix p (reindex p g.val i) 1 1 : ZMod q)) := by ring
    _ = (matrix p i 0 0 : ZMod q)*((matrix p i 1 1 : ZMod q)*(g.val 1 1 : ZMod q)) := by rw [h]
    _ = (g.val 1 1 : ZMod q)*((matrix p i 0 0 : ZMod q)*(matrix p i 1 1 : ZMod q)) := by ring
    _ = (g.val 1 1 : ZMod q)*((matrix p (reindex p g.val i) 0 0 : ZMod q)*
        (matrix p (reindex p g.val i) 1 1 : ZMod q)) := by rw [hi,hj]
    _ = _ := by ring

/-- The literal finite and infinity weights are values at the top-left entry. -/
def weight (χ : DirichletCharacter ℂ q) (i : Index p) : ℂ :=
  (χ⁻¹ (matrix p i 0 0 : ZMod q))^2

lemma weight_coe (χ : DirichletCharacter ℂ q) (b : ZMod p) : weight p χ (b : Index p)=1 := by
  simp [weight,matrix]

lemma weight_infty (χ : DirichletCharacter ℂ q) : weight p χ ∞=(χ⁻¹ (p : ZMod q))^2 := by
  simp [weight,matrix]

/-- Genuine computed double-coset corrections give exact chi^(-2) covariance. -/
lemma weight_covariance (χ : DirichletCharacter ℂ q) (g : Gamma0 q) (i : Index p) :
    weight p χ i*KloostermanCosets.nebentypus χ (gamma0 p hpq g i)=
      KloostermanCosets.nebentypus χ g*weight p χ (reindex p g.val i) := by
  rw [weight,weight,KloostermanCosets.nebentypus_apply,KloostermanCosets.nebentypus_apply,
    ← mul_pow,← map_mul,character_argument p hpq, map_mul,mul_pow]

end DirichletWeylBound.PrimeHeckeCovariance
