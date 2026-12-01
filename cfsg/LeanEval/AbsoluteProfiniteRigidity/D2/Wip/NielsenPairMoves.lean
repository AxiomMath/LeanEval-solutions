module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Tactic.Group

@[expose] public section

/-! Elementary Nielsen transformations preserve the generated subgroup and
unoriented commutator conjugacy class. No completeness theorem is assumed. -/

namespace Submission.NielsenPairMoves

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Conjugacy with either orientation. -/
def UnorientedConj (x y : G) : Prop := IsConj x y ∨ IsConj x y⁻¹

theorem isConj_inv {x y : G} (h : IsConj x y) : IsConj x⁻¹ y⁻¹ := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨g, by rw [← hg, conj_inv]⟩

theorem UnorientedConj.refl (x : G) : UnorientedConj x x :=
  Or.inl (IsConj.refl x)

theorem UnorientedConj.symm {x y : G} (h : UnorientedConj x y) :
    UnorientedConj y x := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by simpa using (isConj_inv h).symm)

theorem UnorientedConj.trans {x y z : G}
    (hxy : UnorientedConj x y) (hyz : UnorientedConj y z) :
    UnorientedConj x z := by
  rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
  · exact Or.inl (hxy.trans hyz)
  · exact Or.inr (hxy.trans hyz)
  · exact Or.inr (hxy.trans (isConj_inv hyz))
  · exact Or.inl (by simpa using hxy.trans (isConj_inv hyz))

theorem UnorientedConj.map {H : Type*} [Group H] (f : G →* H)
    {x y : G} (h : UnorientedConj x y) : UnorientedConj (f x) (f y) := by
  rcases h with h | h
  · exact Or.inl (f.map_isConj h)
  · exact Or.inr (by simpa using f.map_isConj h)

/-- A finite elementary Nielsen transformation sequence on ordered pairs. -/
inductive NielsenEquivalent : G × G → G × G → Prop
  | refl (p) : NielsenEquivalent p p
  | swap (x y) : NielsenEquivalent (x, y) (y, x)
  | invert (x y) : NielsenEquivalent (x, y) (x⁻¹, y)
  | shear (x y) (n : ℤ) : NielsenEquivalent (x, y) (x * y ^ n, y)
  | symm {p q} : NielsenEquivalent p q → NielsenEquivalent q p
  | trans {p q r} : NielsenEquivalent p q → NielsenEquivalent q r → NielsenEquivalent p r

def generatedPair (p : G × G) : Subgroup G := Subgroup.closure ({p.1, p.2} : Set G)

theorem mem_generatedPair_left (x y : G) : x ∈ generatedPair (x, y) :=
  Subgroup.subset_closure (by simp)

theorem mem_generatedPair_right (x y : G) : y ∈ generatedPair (x, y) :=
  Subgroup.subset_closure (by simp)

/-- Swapping a pair reverses its commutator exactly. -/
theorem commutator_swap (x y : G) : ⁅y, x⁆ = ⁅x, y⁆⁻¹ :=
  (commutatorElement_inv x y).symm

/-- Inverting the first entry reverses the commutator up to a known conjugator. -/
theorem commutator_invert (x y : G) : ⁅x⁻¹, y⁆ = x⁻¹ * ⁅x, y⁆⁻¹ * x := by
  simp only [commutatorElement_def]
  group

/-- Every integral right shear preserves the commutator exactly. -/
theorem commutator_shear (x y : G) (n : ℤ) : ⁅x * y ^ n, y⁆ = ⁅x, y⁆ := by
  have h : Commute (y ^ n) y := (Commute.refl y).zpow_left n
  simp only [commutatorElement_def, mul_inv_rev]
  rw [mul_assoc x (y ^ n) y, h.eq]
  group

/-- Elementary Nielsen moves preserve the actual subgroup, not just its rank. -/
theorem NielsenEquivalent.generatedPair_eq {p q : G × G}
    (h : NielsenEquivalent p q) : generatedPair p = generatedPair q := by
  induction h with
  | refl p => rfl
  | swap x y => simp [generatedPair, Set.pair_comm]
  | invert x y =>
      apply le_antisymm <;> apply (Subgroup.closure_le _).mpr
      · intro z hz
        rcases Set.mem_insert_iff.mp hz with hz | hz
        · rw [hz]
          simpa using (generatedPair (x⁻¹, y)).inv_mem (mem_generatedPair_left x⁻¹ y)
        · rw [Set.mem_singleton_iff.mp hz]
          exact mem_generatedPair_right x⁻¹ y
      · intro z hz
        rcases Set.mem_insert_iff.mp hz with hz | hz
        · rw [hz]
          exact (generatedPair (x, y)).inv_mem (mem_generatedPair_left x y)
        · rw [Set.mem_singleton_iff.mp hz]
          exact mem_generatedPair_right x y
  | shear x y n =>
      apply le_antisymm <;> apply (Subgroup.closure_le _).mpr
      · intro z hz
        rcases Set.mem_insert_iff.mp hz with hz | hz
        · rw [hz]
          have hm := (generatedPair (x * y ^ n, y)).mul_mem
            (mem_generatedPair_left (x * y ^ n) y)
            ((generatedPair (x * y ^ n, y)).zpow_mem (mem_generatedPair_right (x * y ^ n) y) (-n))
          simpa [mul_assoc, ← zpow_add] using hm
        · rw [Set.mem_singleton_iff.mp hz]
          exact mem_generatedPair_right (x * y ^ n) y
      · intro z hz
        rcases Set.mem_insert_iff.mp hz with hz | hz
        · rw [hz]
          exact (generatedPair (x, y)).mul_mem (mem_generatedPair_left x y)
            ((generatedPair (x, y)).zpow_mem (mem_generatedPair_right x y) n)
        · rw [Set.mem_singleton_iff.mp hz]
          exact mem_generatedPair_right x y
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every finite elementary Nielsen sequence preserves the unoriented
commutator conjugacy class. -/
theorem NielsenEquivalent.commutator {p q : G × G}
    (h : NielsenEquivalent p q) : UnorientedConj ⁅p.1, p.2⁆ ⁅q.1, q.2⁆ := by
  induction h with
  | refl p => exact UnorientedConj.refl _
  | swap x y => exact Or.inr (by simpa only [commutator_swap x y, inv_inv] using IsConj.refl ⁅x, y⁆)
  | invert x y =>
      apply UnorientedConj.symm
      exact Or.inr (IsConj.symm (isConj_iff.mpr ⟨x⁻¹, by simp [commutator_invert]⟩))
  | shear x y n => simpa only [commutator_shear] using UnorientedConj.refl ⁅x, y⁆
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

end Submission.NielsenPairMoves
