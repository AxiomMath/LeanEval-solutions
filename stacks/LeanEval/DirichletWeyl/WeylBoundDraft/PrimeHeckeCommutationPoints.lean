module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeDigitSums

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeCommutationPoints
open OnePoint PrimeHeckeRepresentatives PrimeHeckeAction KloostermanCosets
open scoped MatrixGroups
variable (p l : ℕ) [Fact p.Prime] [Fact l.Prime]

lemma finite_finite_point (b : ZMod p) (c : ZMod l) (z : UpperHalfPlane) :
    real l (c : Index l) • (real p (b : Index p) • z)=
      UpperHalfPlane.ofComplex (((z : ℂ)+(b.val+p*c.val : ℕ))/(p*l : ℕ)) := by
  have he : ((real l (c : Index l) • (real p (b : Index p) • z) : UpperHalfPlane) : ℂ)=
      ((z : ℂ)+(b.val+p*c.val : ℕ))/(p*l : ℕ) := by
    rw [finite_point,finite_point]
    have hp : (p : ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hl : (l : ℂ)≠0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
    push_cast
    field_simp
    ring
  rw [← he,UpperHalfPlane.ofComplex_apply]

lemma finite_finite_sum (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    (∑ b : ZMod p, ∑ c : ZMod l, F (real l (c : Index l) • (real p (b : Index p) • z))) =
      ∑ c : ZMod l, ∑ b : ZMod p, F (real p (b : Index p) • (real l (c : Index l) • z)) := by
  simp_rw [finite_finite_point]
  rw [Nat.mul_comm l p]
  exact HeckeDigitSums.sum_swap p l (fun k => F (UpperHalfPlane.ofComplex (((z : ℂ)+(k : ℂ))/(p*l : ℕ))))

/-- The mixed branches differ by a literal nonnegative integer translation after modular reindexing. -/
lemma mixed_point (b : ZMod p) (z : UpperHalfPlane) :
    real l ∞ • (real p (b : Index p) • z)=
      translation ((l*b.val/p : ℕ) : ℤ) •
        (real p (((l : ZMod p)*b : ZMod p) : Index p) • (real l ∞ • z)) := by
  apply UpperHalfPlane.ext
  rw [infinite_point,finite_point,translation_eq_T_zpow,UpperHalfPlane.modular_T_zpow_smul]
  simp only [UpperHalfPlane.coe_vadd,finite_point,infinite_point,Int.cast_natCast,Complex.ofReal_natCast]
  have he : ((l : ZMod p)*b).val+p*(l*b.val/p)=l*b.val := by
    have hv : ((l : ZMod p)*b).val=(l*b.val)%p := by
      calc
        _ = ((l*b.val : ℕ) : ZMod p).val := by rw [Nat.cast_mul,ZMod.natCast_zmod_val]
        _ = _ := ZMod.val_natCast _ _
    rw [hv]
    exact Nat.mod_add_div _ _
  have hec := congrArg (fun n : ℕ => (n : ℂ)) he
  have hp : (p : ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast at hec
  field_simp
  linear_combination -hec

lemma mixed_sum (hlp : l.Coprime p) (F : UpperHalfPlane → ℂ)
    (hF : ∀ (n : ℤ) z, F (translation n • z)=F z) (z : UpperHalfPlane) :
    (∑ b : ZMod p, F (real l ∞ • (real p (b : Index p) • z))) =
      ∑ b : ZMod p, F (real p (b : Index p) • (real l ∞ • z)) := by
  let u : (ZMod p)ˣ := ((ZMod.isUnit_iff_coprime l p).mpr hlp).unit
  have hu : (u : ZMod p)=(l : ZMod p) := ((ZMod.isUnit_iff_coprime l p).mpr hlp).unit_spec
  simp_rw [mixed_point,hF]
  simpa only [Units.mulLeft_apply,hu] using
    Equiv.sum_comp u.mulLeft (fun b : ZMod p => F (real p (b : Index p) • (real l ∞ • z)))

lemma infinite_infinite_point (z : UpperHalfPlane) :
    real l ∞ • (real p ∞ • z)=real p ∞ • (real l ∞ • z) := by
  apply UpperHalfPlane.ext
  simp only [infinite_point]
  ring

end DirichletWeylBound.PrimeHeckeCommutationPoints
