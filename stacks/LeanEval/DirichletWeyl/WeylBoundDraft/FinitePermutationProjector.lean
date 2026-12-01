module
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Star.BigOperators

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FinitePermutationProjector
open scoped BigOperators
variable {R : Type*}
variable (H : Subgroup (Equiv.Perm R))

/-- Fixed vectors of an actual finite permutation subgroup. -/
def fixed : Submodule ℂ (R→ℂ) where
  carrier := {U | ∀h : H,∀r,U (h.val r)=U r}
  zero_mem' := by
    change ∀h : H,∀r : R,(0:ℂ)=0
    intros
    rfl
  add_mem' := by intro U V hU hV h r;exact congrArg₂ (·+·) (hU h r) (hV h r)
  smul_mem' := by intro c U hU h r;exact congrArg (c*·) (hU h r)

lemma mem_fixed (U : R→ℂ) : U∈fixed H ↔ ∀h : H,∀r,U (h.val r)=U r := Iff.rfl

variable [Fintype R]
noncomputable instance groupFintype : Fintype H := by
  classical
  exact Fintype.ofFinite H

lemma card_ne_zero : (Fintype.card H:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero

/-- Genuine finite group average on the finite component space. -/
def project (U : R→ℂ) (r : R) : ℂ := (Fintype.card H:ℂ)⁻¹*∑h : H,U (h.val r)

lemma project_add (U V : R→ℂ) : project H (U+V)=project H U+project H V := by
  funext r
  simp only [project,Pi.add_apply,Finset.sum_add_distrib,mul_add]

lemma project_smul (c : ℂ) (U : R→ℂ) : project H (c • U)=c • project H U := by
  funext r
  simp only [project,Pi.smul_apply,smul_eq_mul,←Finset.mul_sum]
  ring

def linear : (R→ℂ) →ₗ[ℂ] (R→ℂ) where
  toFun := project H
  map_add' := project_add H
  map_smul' c U := project_smul H c U

lemma project_apply_perm (U : R→ℂ) (k : H) (r : R) : project H U (k.val r)=project H U r := by
  unfold project
  congr 1
  simpa only [Equiv.coe_mulRight,Subgroup.coe_mul,Equiv.Perm.mul_apply] using
    Equiv.sum_comp (Equiv.mulRight k) (fun h : H=>U (h.val r))

lemma project_mem_fixed (U : R→ℂ) : project H U∈fixed H := project_apply_perm H U

lemma project_eq_self {U : R→ℂ} (hU : U∈fixed H) : project H U=U := by
  change ∀h : H,∀r,U (h.val r)=U r at hU
  funext r
  simp only [project,hU,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←mul_assoc,inv_mul_cancel₀ (card_ne_zero H),one_mul]

lemma project_idempotent (U : R→ℂ) : project H (project H U)=project H U :=
  project_eq_self H (project_mem_fixed H U)

lemma project_pull (U : R→ℂ) (k : H) : project H (fun r=>U (k.val r))=project H U := by
  funext r
  unfold project
  congr 1
  simpa only [Equiv.coe_mulLeft,Subgroup.coe_mul,Equiv.Perm.mul_apply] using
    Equiv.sum_comp (Equiv.mulLeft k) (fun h : H=>U (h.val r))

lemma project_eq_sum (U : R→ℂ) :
    project H U=(Fintype.card H:ℂ)⁻¹ • ∑h : H,(fun r=>U (h.val r)) := by
  funext r
  simp only [project,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]

lemma commute (L : (R→ℂ) →ₗ[ℂ] (R→ℂ))
    (hL : ∀h : H,∀U,L (fun r=>U (h.val r))=(fun r=>(L U) (h.val r))) (U : R→ℂ) :
    L (project H U)=project H (L U) := by
  rw [project_eq_sum,map_smul,map_sum]
  simp_rw [hL]
  exact (project_eq_sum H (L U)).symm

/-- Actual finite Hermitian scalar product, linear in the first variable. -/
def gram (U V : R→ℂ) : ℂ := ∑r,U r*star (V r)

lemma pull_gram (U V : R→ℂ) (k : H) :
    gram (fun r=>U (k.val r)) V=gram U (fun r=>V (k⁻¹.val r)) := by
  unfold gram
  rw [←Equiv.sum_comp k.val (fun r=>U r*star (V (k⁻¹.val r)))]
  apply Finset.sum_congr rfl
  intro r _
  have hk : (k⁻¹).val (k.val r)=r := by
    change (k.val).symm (k.val r)=r
    exact (k.val).symm_apply_apply r
  rw [hk]

lemma project_self_adjoint (U V : R→ℂ) : gram (project H U) V=gram U (project H V) := by
  unfold gram project
  simp only [star_mul,star_sum,map_inv₀,Complex.star_def,Complex.conj_natCast,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (h : H) :
      (∑r,U (h.val r)*star (V r))=(∑r,U r*star (V (h⁻¹.val r))) := pull_gram H U V h
  calc
    _=(Fintype.card H:ℂ)⁻¹*∑h : H,∑r,U (h.val r)*star (V r) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro r _
      simp only [Complex.star_def]
      ring
    _=(Fintype.card H:ℂ)⁻¹*∑h : H,∑r,U r*star (V (h⁻¹.val r)) := by simp_rw [he]
    _=(Fintype.card H:ℂ)⁻¹*∑h : H,∑r,U r*star (V (h.val r)) := by
      congr 1
      exact Equiv.sum_comp (Equiv.inv H) (fun h : H=>∑r,U r*star (V (h.val r)))
    _=_ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro h _
      simp only [Complex.star_def]
      ring

lemma project_orthogonal (U V : R→ℂ) (hV : V∈fixed H) : gram (U-project H U) V=0 := by
  have h := project_self_adjoint H U V
  rw [project_eq_self H hV] at h
  simp only [gram,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h.symm

lemma project_fixed_coordinate (a : R) (ha : ∀h : H,h.val a=a) (U : R→ℂ) : project H U a=U a := by
  simp only [project,ha,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←mul_assoc,inv_mul_cancel₀ (card_ne_zero H),one_mul]

omit [Fintype R] in
lemma delta_mem_fixed [DecidableEq R] (a : R) (ha : ∀h : H,h.val a=a) : Pi.single a (1:ℂ)∈fixed H := by
  intro h r
  by_cases hr : r=a
  · subst r;rw [ha]
  · have hh : h.val r≠a := by
      intro he
      exact hr (h.val.injective (he.trans (ha h).symm))
    simp [hr,hh]

end DirichletWeylBound.FinitePermutationProjector
