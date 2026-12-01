module

public import LeanEval.Ore.Lie.GLNielsen.RegNil3

/-!
# Kernel of a regular strictly upper triangular matrix
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {n : ℕ} {N : Matrix (Fin n) (Fin n) K}

theorem RegUp.ker_supp (hN : RegUp N) {u : Fin n → K} (hu : N *ᵥ u = 0) : Supp 0 u := by
  classical
  by_contra hne
  unfold Supp at hne
  push Not at hne
  obtain ⟨i1, hi1, hu1⟩ := hne
  set S : Finset (Fin n) := Finset.univ.filter fun i => 0 < i.val ∧ u i ≠ 0 with hS
  have hSne : S.Nonempty := ⟨i1, by simp [hS, hi1, hu1]⟩
  obtain ⟨i0, hi0S, hmax⟩ := S.exists_max_image (fun i => i.val) hSne
  have hi0 : 0 < i0.val ∧ u i0 ≠ 0 := by simpa [hS] using hi0S
  obtain ⟨j, hj⟩ : ∃ j, i0.val = j + 1 := ⟨i0.val - 1, by omega⟩
  have hsupp : Supp (j + 1) u := by
    intro i hi
    by_contra hui
    have : i ∈ S := by simp [hS, hui]; omega
    have := hmax i this
    omega
  have hjn : j + 1 < n := by have := i0.2; omega
  have := hN.lead hjn hsupp
  have h0 : (N *ᵥ u) ⟨j, by omega⟩ = 0 := by rw [hu]; rfl
  rw [h0] at this
  have hi0' : i0 = ⟨j + 1, hjn⟩ := Fin.ext hj
  have hne2 : N ⟨j, by omega⟩ ⟨j + 1, hjn⟩ * u ⟨j + 1, hjn⟩ ≠ 0 :=
    mul_ne_zero (hN.2 _ _ rfl) (hi0' ▸ hi0.2)
  exact hne2 this.symm

end CFSG.LeanEval.Ore.GLNielsen
