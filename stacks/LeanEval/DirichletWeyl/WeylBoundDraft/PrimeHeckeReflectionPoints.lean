module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionMatrix

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeReflectionPoints
open OnePoint PrimeHeckeRepresentatives PrimeHeckeAction KloostermanCosets UpperHalfPlane
open scoped MatrixGroups
variable (p : ℕ) [Fact p.Prime]

/-- Negating the finite residue produces precisely one integer translation, or zero at b=0. -/
lemma finite_point (b : ZMod p) (z : UpperHalfPlane) :
    J • (real p (b : Index p) • z) =
      translation (if b=0 then 0 else -1) • (real p ((-b : ZMod p) : Index p) • (J • z)) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply UpperHalfPlane.ext
  rw [coe_J_smul,PrimeHeckeAction.finite_point,translation_eq_T_zpow,modular_T_zpow_smul]
  simp only [coe_vadd,PrimeHeckeAction.finite_point,coe_J_smul,map_div₀,map_add,map_natCast]
  by_cases hb : b=0
  · simp [hb, neg_div]
  · let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let : NeZero b := ⟨hb⟩
    have hn : (-b).val+b.val=p := by
      rw [ZMod.val_neg_of_ne_zero]
      exact Nat.sub_add_cancel (Nat.le_of_lt b.val_lt)
    have hc := congrArg (fun n : ℕ => (n : ℂ)) hn
    push_cast at hc
    simp only [ite_eq_right hb,Int.cast_neg,Int.cast_one,Complex.ofReal_neg,Complex.ofReal_one]
    field_simp
    linear_combination -hc

lemma infinite_point (z : UpperHalfPlane) :
    J • (real p ∞ • z) = real p ∞ • (J • z) := by
  apply UpperHalfPlane.ext
  simp only [coe_J_smul,PrimeHeckeAction.infinite_point,map_mul,map_natCast]
  ring

/-- True negation permutation of the finite prime branches on integer-periodic functions. -/
lemma finite_sum (F : UpperHalfPlane → ℂ)
    (hF : ∀ (n : ℤ) z, F (translation n • z)=F z) (z : UpperHalfPlane) :
    (∑ b : ZMod p, F (J • (real p (b : Index p) • z))) =
      ∑ b : ZMod p, F (real p (b : Index p) • (J • z)) := by
  simp_rw [finite_point,hF]
  exact Equiv.sum_comp (Equiv.neg (ZMod p)) (fun b => F (real p (b : Index p) • (J • z)))

/-- The literal normalized Hecke formula, including its actual character weight, commutes with J. -/
lemma apply_reflection {q : ℕ} (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hF : ∀ (n : ℤ) z, F (translation n • z)=F z) (z : UpperHalfPlane) :
    PrimeHeckeAction.apply p χ (fun w => F (J • w)) z =
      PrimeHeckeAction.apply p χ F (J • z) := by
  simp only [PrimeHeckeAction.apply,sum_formula]
  rw [finite_sum p F hF z,infinite_point]

end DirichletWeylBound.PrimeHeckeReflectionPoints
