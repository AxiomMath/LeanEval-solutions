module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.End

/-!
# A permutation representation from generators permuting a finite family of points
-/

public section

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

theorem exists_perm_rep {G X : Type*} [Group G] [MulAction G X] {n : ℕ} (vec : Fin n → X)
    (hvec : Function.Injective vec) (S : Set G) (hS : Subgroup.closure S = ⊤)
    (π : G → Equiv.Perm (Fin n)) (hπ : ∀ s ∈ S, ∀ i, s • vec i = vec (π s i)) :
    ∃ ρ : G →* Equiv.Perm (Fin n), (∀ s ∈ S, ρ s = π s) ∧ ∀ g i, g • vec i = vec (ρ g i) := by
  let St : Subgroup G :=
    { carrier := {g | (∀ i, ∃ j, g • vec i = vec j) ∧ (∀ i, ∃ j, g⁻¹ • vec i = vec j)}
      one_mem' := ⟨fun i => ⟨i, by simp⟩, fun i => ⟨i, by simp⟩⟩
      mul_mem' := by
        rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
        refine ⟨fun i => ?_, fun i => ?_⟩
        · obtain ⟨j, hj⟩ := hh i
          obtain ⟨k, hk⟩ := hg j
          exact ⟨k, by rw [mul_smul, hj, hk]⟩
        · obtain ⟨j, hj⟩ := hg' i
          obtain ⟨k, hk⟩ := hh' j
          exact ⟨k, by rw [mul_inv_rev, mul_smul, hj, hk]⟩
      inv_mem' := by
        rintro g ⟨hg, hg'⟩
        exact ⟨hg', fun i => by simpa using hg i⟩ }
  have hSt : ∀ g : G, ∀ i, ∃ j, g • vec i = vec j := by
    intro g i
    have : g ∈ St := by
      have : (⊤ : Subgroup G) ≤ St := by
        rw [← hS, Subgroup.closure_le]
        intro s hs
        refine ⟨fun i => ⟨π s i, hπ s hs i⟩, fun i => ⟨(π s).symm i, ?_⟩⟩
        have := hπ s hs ((π s).symm i)
        rw [Equiv.apply_symm_apply] at this
        rw [← this, inv_smul_smul]
      exact this (Subgroup.mem_top g)
    exact this.1 i
  choose f hf using hSt
  have fmul : ∀ g h i, f (g * h) i = f g (f h i) := by
    intro g h i
    apply hvec
    rw [← hf, mul_smul, hf h i, hf g]
  have fone : ∀ i, f 1 i = i := by
    intro i
    apply hvec
    rw [← hf, one_smul]
  let ρ : G →* Equiv.Perm (Fin n) :=
    { toFun := fun g => ⟨f g, f g⁻¹, fun i => by rw [← fmul, inv_mul_cancel, fone],
        fun i => by rw [← fmul, mul_inv_cancel, fone]⟩
      map_one' := Equiv.ext fun i => fone i
      map_mul' := fun g h => Equiv.ext fun i => fmul g h i }
  refine ⟨ρ, fun s hs => ?_, fun g i => hf g i⟩
  refine Equiv.ext fun i => ?_
  apply hvec
  rw [← hπ s hs i]
  exact (hf s i).symm

end CFSG.LeanEval.Ore.TrialityD4Cert2
