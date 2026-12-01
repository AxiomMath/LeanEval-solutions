module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Basic

@[expose] public section

namespace Submission.AffineFiniteOrbitRigidity

/-- A permutation preserving a finite set has a common positive period on that set. -/
theorem exists_pos_iterate_eq_on {α : Type*} (σ : Equiv α α) (S : Finset α)
    (hS : S.map σ.toEmbedding = S) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ S, (σ : α → α)^[n] x = x := by
  classical
  have hmem (x : α) (hx : x ∈ S) : σ x ∈ S := by
    rw [← hS]
    exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  let f : S → S := fun x => ⟨σ x, hmem x x.property⟩
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact σ.injective (congrArg Subtype.val h)
  have hp := Function.injective_iff_iterate_factorial_card_eq_id.mp hi
  have hs : Function.Semiconj (fun x : S => (x : α)) f σ := fun _ => rfl
  refine ⟨(Fintype.card S).factorial, Nat.factorial_pos _, ?_⟩
  intro x hx
  have h := hs.iterate_right (Fintype.card S).factorial ⟨x, hx⟩
  rw [hp] at h
  exact h.symm

/-- The difference of affine iterates is the iterate of the difference map. -/
theorem iterate_sub {G : Type*} [AddGroup G] (σ : G → G) (L : G → G)
    (hL : ∀ x y, σ x - σ y = L (x - y)) (n : ℕ) (x y : G) :
    σ^[n] x - σ^[n] y = L^[n] (x - y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply', hL, ih]

/-- No nonzero periodic differences implies that a finite invariant set has at most one point. -/
theorem card_le_one_of_aperiodic_differences {G : Type*} [AddGroup G]
    (σ : Equiv G G) (L : G → G)
    (hL : ∀ x y, σ x - σ y = L (x - y))
    (hper : ∀ (n : ℕ), 0 < n → ∀ v : G, L^[n] v = v → v = 0)
    (S : Finset G) (hS : S.map σ.toEmbedding = S) : S.card ≤ 1 := by
  obtain ⟨n, hn, hp⟩ := exists_pos_iterate_eq_on σ S hS
  apply Finset.card_le_one.mpr
  intro x hx y hy
  apply sub_eq_zero.mp
  apply hper n hn (x - y)
  rw [← iterate_sub σ L hL n x y, hp x hx, hp y hy]

end Submission.AffineFiniteOrbitRigidity
