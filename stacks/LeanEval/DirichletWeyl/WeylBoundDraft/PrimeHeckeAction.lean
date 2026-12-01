module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeCovariance
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeAction
open Matrix Matrix.SpecialLinearGroup OnePoint PrimeHeckeRepresentatives PrimeHeckeCovariance
open CongruenceSubgroup MeasureTheory
open scoped MatrixGroups
variable (p : ℕ) [Fact p.Prime]

/-- The actual determinant-p matrices regarded in GL(2,Q). -/
def rational (i : Index p) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero ((matrix p i).map (Int.castRingHom ℚ)) (by
    change ((matrix p i).map (fun x : ℤ => (x : ℚ))).det ≠ 0
    rw [← Int.cast_det,det_matrix]
    exact_mod_cast (Fact.out : p.Prime).ne_zero)

/-- The same rational matrices acting on the genuine upper half-plane. -/
def real (i : Index p) : GL (Fin 2) ℝ := (rational p i).map (Rat.castHom ℝ)

lemma real_entry (i : Index p) (j k : Fin 2) : real p i j k=(matrix p i j k : ℝ) := by
  simp [real,rational,GeneralLinearGroup.map_apply]

lemma real_det (i : Index p) : (real p i).det.val=(p:ℝ) := by
  change Matrix.det (real p i).val=_
  have h : (real p i).val=(matrix p i).map (Int.castRingHom ℝ) := by
    ext j k
    exact real_entry p i j k
  rw [h]
  change ((matrix p i).map (fun x : ℤ => (x : ℝ))).det=(p:ℝ)
  rw [← Int.cast_det,det_matrix]
  rfl

lemma real_det_pos (i : Index p) : 0 < (real p i).det.val := by
  rw [real_det]
  exact_mod_cast (Fact.out : p.Prime).pos

/-- Literal evaluation point (z+b)/p of the finite branch. -/
lemma finite_point (b : ZMod p) (z : UpperHalfPlane) :
    ((real p (b : Index p) • z : UpperHalfPlane) : ℂ)=((z:ℂ)+(b.val:ℂ))/(p:ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (real_det_pos p _)]
  simp only [UpperHalfPlane.num,UpperHalfPlane.denom,real_entry,matrix,OnePoint.elim_some]
  norm_num
  simp only [ZMod.cast_eq_val,Complex.ofReal_natCast]

/-- Literal evaluation point p*z of the infinity branch. -/
lemma infinite_point (z : UpperHalfPlane) :
    ((real p ∞ • z : UpperHalfPlane) : ℂ)=(p:ℂ)*(z:ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (real_det_pos p _)]
  simp [UpperHalfPlane.num,UpperHalfPlane.denom,real_entry,matrix]

variable {q : ℕ} (hpq : p.Coprime q)

lemma real_factorization (g : Gamma0 q) (i : Index p) :
    real p i*mapGL ℝ g.val=mapGL ℝ (gamma0 p hpq g i).val*real p (reindex p g.val i) := by
  apply GeneralLinearGroup.ext
  intro j k
  have h := congrArg (fun M : Mat2 => (M j k : ℝ)) (PrimeHeckeReduction.gamma_factorization p g.val i)
  have hm (a : PrimeHeckeRepresentatives.SL2) (j k : Fin 2) : (mapGL ℝ a) j k=(a j k : ℝ) := rfl
  simpa only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,real_entry,hm,
    Int.cast_add,Int.cast_mul,gamma0] using h.symm

lemma point_factorization (g : Gamma0 q) (i : Index p) (z : UpperHalfPlane) :
    real p i • (g.val • z)=(gamma0 p hpq g i).val • (real p (reindex p g.val i) • z) := by
  change real p i • ((mapGL ℝ g.val) • z)=
    (mapGL ℝ (gamma0 p hpq g i).val) • (real p (reindex p g.val i) • z)
  rw [← mul_smul,real_factorization p hpq,mul_smul]

/-- The original unnormalized finite prime Hecke sum, with its proved character convention. -/
def sum (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑ i : Index p, weight p χ i*F (real p i • z)

/-- The literal p^(-1/2) normalized prime Hecke expression. -/
def apply (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  (Real.sqrt p : ℂ)⁻¹*sum p χ F z

lemma sum_formula (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    sum p χ F z=(∑ b : ZMod p, F (real p (b : Index p) • z))+
      (χ⁻¹ (p : ZMod q))^2*F (real p ∞ • z) := by
  have h := Fintype.sum_option (fun i : Option (ZMod p) => weight p χ i*F (real p i • z))
  change sum p χ F z=weight p χ ∞*F (real p ∞ • z)+
    ∑ b : ZMod p, weight p χ (b : Index p)*F (real p (b : Index p) • z) at h
  simpa only [weight_infty,weight_coe,one_mul,add_comm] using h

include hpq in
/-- Genuine Gamma0 covariance of the literal weighted finite sum. -/
lemma sum_automorphic (χ : DirichletCharacter ℂ q) {F : UpperHalfPlane → ℂ}
    (hF : ∀ (g : Gamma0 q) z, F (g.val • z)=KloostermanCosets.nebentypus χ g*F z)
    (g : Gamma0 q) (z : UpperHalfPlane) :
    sum p χ F (g.val • z)=KloostermanCosets.nebentypus χ g*sum p χ F z := by
  unfold sum
  simp_rw [point_factorization p hpq,hF,← mul_assoc,weight_covariance p hpq,mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (reindex p g.val) (fun i : Index p => weight p χ i*F (real p i • z))

include hpq in
lemma apply_automorphic (χ : DirichletCharacter ℂ q) {F : UpperHalfPlane → ℂ}
    (hF : ∀ (g : Gamma0 q) z, F (g.val • z)=KloostermanCosets.nebentypus χ g*F z)
    (g : Gamma0 q) (z : UpperHalfPlane) :
    apply p χ F (g.val • z)=KloostermanCosets.nebentypus χ g*apply p χ F z := by
  rw [apply,sum_automorphic p hpq χ hF,apply]
  ring

lemma measurable_sum (χ : DirichletCharacter ℂ q) {F : UpperHalfPlane → ℂ} (hF : Measurable F) :
    Measurable (sum p χ F) := by
  apply Finset.measurable_sum
  intro i hi
  exact measurable_const.mul (hF.comp (continuous_const_smul (real p i)).measurable)

lemma measurable_apply (χ : DirichletCharacter ℂ q) {F : UpperHalfPlane → ℂ} (hF : Measurable F) :
    Measurable (apply p χ F) := measurable_const.mul (measurable_sum p χ hF)

end DirichletWeylBound.PrimeHeckeAction
