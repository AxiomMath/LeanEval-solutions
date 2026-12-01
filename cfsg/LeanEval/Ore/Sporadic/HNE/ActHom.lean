module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# A group acting on a finite family of points of a module: the permutation representation
-/

public section

namespace CFSG.LeanEval.Ore.HNE

variable {K W ι : Type*} [Group K] [MulAction K W]

/-- `g` permutes the points `S i` among themselves -/
@[expose] def ActPres (S : ι → W) (g : K) : Prop := ∀ i, ∃ j, g • S i = S j

theorem actPres_one (S : ι → W) : ActPres S (1 : K) := fun i => ⟨i, one_smul _ _⟩

theorem actPres_mul {S : ι → W} {g h : K} (hg : ActPres S g) (hh : ActPres S h) :
    ActPres S (g * h) := fun i => by
  obtain ⟨j, hj⟩ := hh i
  obtain ⟨k, hk⟩ := hg j
  exact ⟨k, by rw [mul_smul, hj, hk]⟩

theorem actPres_inv [Finite ι] {S : ι → W} (hS : Function.Injective S) {g : K}
    (hg : ActPres S g) : ActPres S g⁻¹ := by
  choose f hf using hg
  have hinj : Function.Injective f := by
    intro i j hij
    apply hS
    have : g • S i = g • S j := by rw [hf i, hf j, hij]
    exact smul_left_cancel g this
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.1 hinj
  intro j
  obtain ⟨i, rfl⟩ := hsurj j
  exact ⟨i, by rw [← hf i, inv_smul_smul]⟩

theorem actPres_closure [Finite ι] {S : ι → W} (hS : Function.Injective S) {s : Set K}
    (hs : ∀ g ∈ s, ActPres S g) : ∀ g ∈ Subgroup.closure s, ActPres S g := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hs x hx
  | one => exact actPres_one S
  | mul x y _ _ hx hy => exact actPres_mul hx hy
  | inv x _ hx => exact actPres_inv hS hx

/-- the permutation representation on the index set -/
theorem exists_actHom [Finite ι] {S : ι → W} (hS : Function.Injective S)
    (h : ∀ g : K, ActPres S g) : ∃ ρ : K →* Equiv.Perm ι, ∀ g i, S (ρ g i) = g • S i := by
  choose f hf using h
  have hmul : ∀ g h i, f (g * h) i = f g (f h i) := by
    intro g h i
    apply hS
    rw [← hf (g * h) i, mul_smul, hf h i, hf g (f h i)]
  have hone : ∀ i, f 1 i = i := by
    intro i
    apply hS
    rw [← hf 1 i, one_smul]
  let ρ : K →* Equiv.Perm ι :=
    { toFun := fun g =>
        { toFun := f g
          invFun := f g⁻¹
          left_inv := fun i => by rw [← hmul, inv_mul_cancel, hone]
          right_inv := fun i => by rw [← hmul, mul_inv_cancel, hone] }
      map_one' := by ext i; exact hone i
      map_mul' := fun g h => by ext i; exact hmul g h i }
  exact ⟨ρ, fun g i => (hf g i).symm⟩

end CFSG.LeanEval.Ore.HNE
