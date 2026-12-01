module

public import LeanEval.Ore.Lie.ExcResidue.Q4E8Cert

/-!
# `E8(4)` certificate utilities (S-independent)

* `layer_E8`: a layer of roots of level `d` from two finite checks (for `decide +kernel`);
* `gf4_unit_cases`: a unit `≠ 1` of `GF4` is `ω` or `ω²`;
* the values `u ^ (∓d)` for `u ∈ {ω, ω²}`.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

/-- a vector from a list of integers -/
@[expose] def vecOfList (l : List ℤ) : Fin Tag.E8.rank → ℤ := fun i => l.getD i.val 0

theorem layer_E8 (d : ℤ) (L : List (Fin Tag.E8.rank → ℤ))
    (h1 : ∀ α ∈ L, α ∈ rootFinset Tag.E8 ∧ α (routePNode Tag.E8) = d)
    (h2 : ∀ α ∈ rootFinset Tag.E8, α (routePNode Tag.E8) = d → α ∈ L) :
    ∀ α, (IsRoot Tag.E8 α ∧ parabolicDegree Tag.E8 (pathSet nodeE8) α = d) ↔ α ∈ L := by
  have hJ : routePJ Tag.E8 = pathSet nodeE8 := routePJ_eq_pathSet (by decide)
  intro α
  rw [← hJ, parabolicDegree_routePJ_tl]
  constructor
  · rintro ⟨hr, hd⟩
    exact h2 α (mem_rootFinset.2 hr) hd
  · intro hα
    exact ⟨mem_rootFinset.1 (h1 α hα).1, (h1 α hα).2⟩

theorem gf4_unit_cases (u : GF4ˣ) (hu : u ≠ 1) : (u : GF4) = GF4.w ∨ (u : GF4) = GF4.v := by
  have h0 : (u : GF4) ≠ 0 := u.ne_zero
  have h1 : (u : GF4) ≠ 1 := fun h => hu (Units.ext h)
  generalize (u : GF4) = x at h0 h1
  cases x
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- If `S T S = T` (so `S⁻¹` is conjugate to `S`), the cover with `S` gives the cover with `S⁻¹`. -/
theorem covm_of_cov1 {n : ℕ} {K : Type} [Field K] (S T : Matrix.SpecialLinearGroup (Fin n) K)
    (hST : S * T * S = T)
    (h : ∀ A : Matrix.SpecialLinearGroup (Fin n) K,
      ∃ P Q : Matrix.SpecialLinearGroup (Fin n) K, A = P * S * P⁻¹ * (Q * S ^ (1 : ℤ) * Q⁻¹)) :
    ∀ A : Matrix.SpecialLinearGroup (Fin n) K,
      ∃ P Q : Matrix.SpecialLinearGroup (Fin n) K, A = P * S * P⁻¹ * (Q * S ^ (-1 : ℤ) * Q⁻¹) := by
  intro A
  obtain ⟨P, Q, hA⟩ := h A
  refine ⟨P, Q * T⁻¹, ?_⟩
  have h1 : T * S = S⁻¹ * T := by
    calc T * S = S⁻¹ * (S * T * S) := by group
      _ = S⁻¹ * T := by rw [hST]
  have h2 : T⁻¹ * S⁻¹ * T = S := by
    calc T⁻¹ * S⁻¹ * T = T⁻¹ * (S⁻¹ * T) := by group
      _ = T⁻¹ * (T * S) := by rw [h1]
      _ = S := by group
  rw [hA]
  simp only [zpow_one, zpow_neg_one]
  congr 1
  calc Q * S * Q⁻¹ = Q * (T⁻¹ * S⁻¹ * T) * Q⁻¹ := by rw [h2]
    _ = Q * T⁻¹ * S⁻¹ * (Q * T⁻¹)⁻¹ := by group

end CFSG.LeanEval.Ore.ExcResidue
