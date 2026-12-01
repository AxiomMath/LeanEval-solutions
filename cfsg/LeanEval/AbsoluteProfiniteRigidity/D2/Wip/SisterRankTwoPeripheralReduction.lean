module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupPeripheralCommutatorPower
public import Mathlib.Algebra.Group.Subgroup.Map

@[expose] public section

/-! Precise reduction of rank-two invariant subgroups to Nielsen boundary
criteria and periodic peripheral conjugacy. The classical inputs remain explicit. -/
namespace Submission.SisterRankTwoPeripheralReduction

open Submission.SisterBundleMappingTorus
open Submission.SisterPeripheralConjugacy
open Submission.FreeGroupPeripheralCommutatorPower

noncomputable section

def NielsenBoundaryPreserving : Prop :=
  ∀ e : MulAut FibreGroup, IsConj (e peripheral) peripheral ∨
    IsConj (e peripheral) peripheral⁻¹

def PeriodicConjugacyPeripheral : Prop :=
  ∀ d : ℕ, 0 < d → ∀ x : FibreGroup,
    IsConj ((sisterMonodromyAut ^ d) x) x →
      ∃ n : ℤ, IsConj x (peripheral ^ n)

def NielsenCommutatorGenerates : Prop :=
  ∀ x y : FibreGroup, (IsConj (x * y * x⁻¹ * y⁻¹) peripheral ∨
    IsConj (x * y * x⁻¹ * y⁻¹) peripheral⁻¹) →
      Subgroup.closure ({x, y} : Set FibreGroup) = ⊤

theorem isConj_inv {G : Type*} [Group G] {x y : G} (h : IsConj x y) :
    IsConj x⁻¹ y⁻¹ := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  apply isConj_iff.mpr
  exact ⟨g, by simpa [mul_assoc] using congrArg Inv.inv hg⟩

theorem automorphism_square_periodic {G : Type*} [Group G]
    (e : MulAut G) (x : G) (h : IsConj (e x) x ∨ IsConj (e x) x⁻¹) :
    IsConj ((e ^ 2) x) x := by
  rcases h with h | h
  · exact (e.toMonoidHom.map_isConj h).trans h
  · have h₁ := e.toMonoidHom.map_isConj h
    have h₂ := isConj_inv h
    simp only [map_inv, inv_inv] at h₁ h₂
    exact h₁.trans h₂

/-- Remove the inner twist after squaring a periodic conjugacy class. -/
theorem twisted_square_periodic (g x : FibreGroup) (d : ℕ)
    (h : IsConj (((MulAut.conj g * sisterMonodromyAut ^ d) ^ 2) x) x) :
    IsConj ((sisterMonodromyAut ^ (d + d)) x) x := by
  let t := g * (sisterMonodromyAut ^ d) g
  have he : ((MulAut.conj g * sisterMonodromyAut ^ d) ^ 2) x =
      t * ((sisterMonodromyAut ^ (d + d)) x) * t⁻¹ := by
    simp only [pow_two, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv,
      pow_add, t]
    group
  apply IsConj.trans _ h
  exact isConj_iff.mpr ⟨t, he.symm⟩

/-- The basis commutator of a rank-two invariant subgroup is a nontrivial
periodic conjugacy class for a positive power of the original monodromy. -/
theorem invariant_basis_commutator_periodic
    (hnielsen : NielsenBoundaryPreserving)
    (U : Subgroup FibreGroup) (e : FibreGroup ≃* U) (g : FibreGroup) (d : ℕ)
    (hmap : U.map (MulAut.conj g * sisterMonodromyAut ^ d).toMonoidHom = U) :
    let f : FibreGroup →* FibreGroup := U.subtype.comp e.toMonoidHom
    f peripheral ≠ 1 ∧ IsConj ((sisterMonodromyAut ^ (d + d)) (f peripheral))
      (f peripheral) := by
  let ψ := MulAut.conj g * sisterMonodromyAut ^ d
  let r : U ≃* U := (ψ.subgroupMap U).trans (MulEquiv.subgroupCongr hmap)
  let β : MulAut FibreGroup := (e.trans r).trans e.symm
  let f : FibreGroup →* FibreGroup := U.subtype.comp e.toMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hβ (x : FibreGroup) : f (β x) = ψ (f x) := by
    simp only [f, β, r, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    exact MulEquiv.subgroupCongr_apply hmap _
  have hc : IsConj (ψ (f peripheral)) (f peripheral) ∨
      IsConj (ψ (f peripheral)) (f peripheral)⁻¹ := by
    rcases hnielsen β with h | h
    · left
      simpa only [hβ] using f.map_isConj h
    · right
      simpa only [hβ, map_inv] using f.map_isConj h
  refine ⟨?_, twisted_square_periodic g (f peripheral) d
    (automorphism_square_periodic ψ (f peripheral) hc)⟩
  intro h
  exact peripheral_ne_one (hf (h.trans f.map_one.symm))

/-- All remaining rank-two inputs are explicit and independent. -/
theorem invariant_subgroup_eq_top
    (hnielsen : NielsenBoundaryPreserving)
    (hperiodic : PeriodicConjugacyPeripheral)
    (hgenerate : NielsenCommutatorGenerates)
    (U : Subgroup FibreGroup) (e : FibreGroup ≃* U) (g : FibreGroup) (d : ℕ)
    (hd : 0 < d)
    (hmap : U.map (MulAut.conj g * sisterMonodromyAut ^ d).toMonoidHom = U) :
    U = ⊤ := by
  let f : FibreGroup →* FibreGroup := U.subtype.comp e.toMonoidHom
  let x := f fibreGeneratorA
  let y := f fibreGeneratorB
  have hw : f peripheral = x * y * x⁻¹ * y⁻¹ := by
    simp only [peripheral, map_mul, map_inv, x, y]
  obtain ⟨hne, hper⟩ := invariant_basis_commutator_periodic hnielsen U e g d hmap
  obtain ⟨n, hn⟩ := hperiodic (d + d) (by omega) (f peripheral) hper
  obtain ⟨z, hz⟩ := isConj_iff.mp hn.symm
  have hcomm : x * y ≠ y * x := by
    intro he
    apply hne
    rw [hw, he]
    group
  have hunit := exponent_eq_one_or_neg_one x y z n hcomm (hw.symm.trans hz.symm)
  have hg : Subgroup.closure ({x, y} : Set FibreGroup) = ⊤ := by
    apply hgenerate
    rcases hunit with h | h
    · left; simpa [h, hw] using hn
    · right; simpa [h, hw] using hn
  apply top_unique
  rw [← hg]
  apply (Subgroup.closure_le U).mpr
  intro v hv
  rcases hv with hv | hv
  · rw [hv]
    exact (e fibreGeneratorA).property
  · rw [Set.mem_singleton_iff.mp hv]
    exact (e fibreGeneratorB).property

end
end Submission.SisterRankTwoPeripheralReduction
