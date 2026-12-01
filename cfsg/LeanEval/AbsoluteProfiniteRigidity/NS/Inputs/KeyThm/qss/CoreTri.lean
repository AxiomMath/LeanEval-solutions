module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Function.Basic

/-! # Triangular systems (node `kt-qss`) -/

public section

namespace NikolovSegal.KeyThm.QSS

universe u v

/-- A *triangular* system: the `s`-th equation `Φ w s (w s) = κ s` is bijective in the unknown
`w s` and depends on the other unknowns only through those of strictly larger `dep`. -/
theorem tri_solve {ι : Type u} [Fintype ι] {S : Type v} [Nonempty S] (dep : ι → ℕ)
    (Φ : (ι → S) → ι → S → S) (hbij : ∀ w s, Function.Bijective (Φ w s))
    (hdep : ∀ w w' s, (∀ u, dep s < dep u → w u = w' u) → ∀ c, Φ w s c = Φ w' s c)
    (κ : ι → S) : ∃ w : ι → S, ∀ s, Φ w s (w s) = κ s := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›
  set M : ℕ := Finset.univ.sup dep with hM
  have hle : ∀ s, dep s ≤ M := fun s => Finset.le_sup (f := dep) (Finset.mem_univ s)
  -- Q t : the equations of depth ≥ t are solved
  have key : ∀ k : ℕ, ∃ w : ι → S, ∀ s, M + 1 - k ≤ dep s → Φ w s (w s) = κ s := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => s₀, fun s hs => ?_⟩
      have := hle s; omega
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih
      by_cases hk : k ≤ M
      · let t := M - k
        refine ⟨fun s => if dep s = t then Function.surjInv (hbij w s).2 (κ s) else w s, ?_⟩
        intro s hs
        set w' : ι → S := fun s => if dep s = t then Function.surjInv (hbij w s).2 (κ s) else w s
          with hw'
        have hagree : ∀ u, t < dep u → w' u = w u := by
          intro u hu
          simp only [hw']
          rw [if_neg (by omega)]
        by_cases hst : dep s = t
        · have h1 : w' s = Function.surjInv (hbij w s).2 (κ s) := by
            simp only [hw']; rw [if_pos hst]
          rw [h1, hdep w' w s (fun u hu => hagree u (by omega))]
          exact Function.surjInv_eq (hbij w s).2 (κ s)
        · have h1 : w' s = w s := by simp only [hw']; rw [if_neg hst]
          have hs' : M + 1 - k ≤ dep s := by omega
          rw [h1, hdep w' w s (fun u hu => hagree u (by omega))]
          exact hw s hs'
      · refine ⟨w, fun s hs => ?_⟩
        exact hw s (by omega)
  obtain ⟨w, hw⟩ := key (M + 1)
  exact ⟨w, fun s => hw s (by omega)⟩

end NikolovSegal.KeyThm.QSS
