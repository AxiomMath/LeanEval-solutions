module
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Defs

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.BoundaryScalarProjection
open Classical Complex
variable {q : ℕ} [NeZero q]

/-- Scalar behavior on every unit; unit averaging distinguishes all Dirichlet characters. -/
def HasCharacter (ψ : DirichletCharacter ℂ q) (K : ZMod q × ZMod q→ℂ) : Prop :=
  ∀ (u : (ZMod q)ˣ) (c d : ZMod q),K ((u:ZMod q)*c,(u:ZMod q)*d)=ψ u*K (c,d)

lemma sum_units (ψ : DirichletCharacter ℂ q) :
    ∑u : (ZMod q)ˣ,ψ u=if ψ=1 then (Fintype.card (ZMod q)ˣ:ℂ) else 0 := by
  by_cases hψ : ψ=1
  · simp only [hψ,ite_true,MulChar.one_apply_coe,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  · rw [ite_eq_right hψ]
    obtain ⟨u,hu⟩ := MulChar.ne_one_iff.mp hψ
    apply eq_zero_of_mul_eq_self_left hu
    simpa only [Finset.mul_sum,←map_mul,←Units.val_mul] using
      (Group.mulLeft_bijective u).sum_comp (fun v : (ZMod q)ˣ=>ψ v)

lemma sum_ratio (ψ φ : DirichletCharacter ℂ q) :
    ∑u : (ZMod q)ˣ,ψ⁻¹ u*φ u=
      if φ=ψ then (Fintype.card (ZMod q)ˣ:ℂ) else 0 := by
  simp_rw [←MulChar.mul_apply]
  rw [sum_units]
  simp only [inv_mul_eq_one,eq_comm]

/-- The genuine finite unit-character projector on uncurried rows. -/
def project (ψ : DirichletCharacter ℂ q) : (ZMod q × ZMod q→ℂ)→ₗ[ℂ](ZMod q × ZMod q→ℂ) where
  toFun K := fun cd=>(Fintype.card (ZMod q)ˣ:ℂ)⁻¹*
    ∑u : (ZMod q)ˣ,ψ⁻¹ u*K ((u:ZMod q)*cd.1,(u:ZMod q)*cd.2)
  map_add' K L := by
    ext cd
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' z K := by
    ext cd
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [show ∀u : (ZMod q)ˣ,ψ⁻¹ u*(z*K ((u:ZMod q)*cd.1,(u:ZMod q)*cd.2))=
      z*(ψ⁻¹ u*K ((u:ZMod q)*cd.1,(u:ZMod q)*cd.2)) by intro u;ring]
    rw [←Finset.mul_sum]
    ring

lemma project_eigen (ψ φ : DirichletCharacter ℂ q) (K : ZMod q × ZMod q→ℂ)
    (hK : HasCharacter φ K) : project ψ K=if φ=ψ then K else 0 := by
  change ∀ (u : (ZMod q)ˣ) (c d : ZMod q),K ((u:ZMod q)*c,(u:ZMod q)*d)=φ u*K (c,d) at hK
  ext cd
  change (Fintype.card (ZMod q)ˣ:ℂ)⁻¹*(∑u : (ZMod q)ˣ,ψ⁻¹ u*K ((u:ZMod q)*cd.1,(u:ZMod q)*cd.2))=_
  simp_rw [hK,←mul_assoc]
  rw [←Finset.sum_mul,sum_ratio]
  have hc : (Fintype.card (ZMod q)ˣ:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases h : φ=ψ
  · simp only [h,ite_true,inv_mul_cancel_left₀ hc]
  · simp only [h,ite_false,zero_mul,mul_zero,Pi.zero_apply]

lemma project_fixed (ψ : DirichletCharacter ℂ q) (K : ZMod q × ZMod q→ℂ)
    (hK : HasCharacter ψ K) : project ψ K=K := by
  simpa only [ite_true] using project_eigen ψ ψ K hK

end DirichletWeylBound.BoundaryScalarProjection
