module

public import LeanEval.Ore.Lie.POmegaPlus.Peel.Schur
public import LeanEval.Ore.Lie.POmegaPlus.Piv.Stage1
public import LeanEval.Ore.Lie.POmegaPlus.Piv.StepB

/-!
# Pivot lemma

Every non-scalar isometry `g` of the rank-`n+1` model is `O`-conjugate to an element `M` with pivot
`M(f₀,f₀) = 1` (**proved**, `Piv/Stage1.lean`).  When `n` is odd and `q` odd the pivot can moreover be
chosen with Schur complement `≠ −1` (**open**, `pivot_not_minus_one`; this is the only place the
induction needs more than the pivot: for `n` even, or in characteristic `2`, a scalar Schur complement
`±1` is harmless).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix CFSG.LeanEval.Ore.Piv

/-- Stage 2: for `n` odd and `2 ≠ 0` in `K`, a pivot-`1` conjugate with Schur complement `≠ −1`
(Steps A and B of `Piv/StepA.lean`, `Piv/StepB.lean`). -/
theorem pivot_not_minus_one (n : ℕ) (hn : 2 ≤ n) (hodd : Odd n) (K : Type) [Field K] (h2 : (2 : K) ≠ 0)
    (g : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) (hgi : g ∈ isoGrp (StatedQuadPlus (n + 1) K))
    (hgZ : g ∉ StatedScalars (Fin (n + 1) ⊕ Fin (n + 1)) K) :
    ∃ k ∈ isoGrp (StatedQuadPlus (n + 1) K),
      ((k * g * k⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
        Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1 ∧
      schurP n ((k * g * k⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
        Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) ≠ (-1 : K) • 1 := by
  obtain ⟨k₁, hk₁, hp₁⟩ := exists_pivot_one (by omega) g hgi hgZ
  have hMi : k₁ * g * k₁⁻¹ ∈ isoGrp (StatedQuadPlus (n + 1) K) :=
    (isoGrp _).mul_mem ((isoGrp _).mul_mem hk₁ hgi) ((isoGrp _).inv_mem hk₁)
  by_cases hG : schurP n ((k₁ * g * k₁⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
      Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) = (-1 : K) • 1
  · by_cases hc : cvec (k₁ * g * k₁⁻¹) = 0
    · obtain ⟨k₂, hk₂, hp₂, hc₂⟩ := stepB hn h2 _ hMi hp₁ hG hc
      have hM₂i : k₂ * (k₁ * g * k₁⁻¹) * k₂⁻¹ ∈ isoGrp (StatedQuadPlus (n + 1) K) :=
        (isoGrp _).mul_mem ((isoGrp _).mul_mem hk₂ hMi) ((isoGrp _).inv_mem hk₂)
      by_cases hG₂ : schurP n ((k₂ * (k₁ * g * k₁⁻¹) * k₂⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
          Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) = (-1 : K) • 1
      · obtain ⟨k₃, hk₃, hp₃, hG₃⟩ := stepA hn _ hM₂i hp₂ hG₂ hc₂
        refine ⟨k₃ * k₂ * k₁, (isoGrp _).mul_mem ((isoGrp _).mul_mem hk₃ hk₂) hk₁, ?_⟩
        have e : (k₃ * k₂ * k₁) * g * (k₃ * k₂ * k₁)⁻¹ = k₃ * (k₂ * (k₁ * g * k₁⁻¹) * k₂⁻¹) * k₃⁻¹ := by
          group
        rw [e]; exact ⟨hp₃, hG₃⟩
      · refine ⟨k₂ * k₁, (isoGrp _).mul_mem hk₂ hk₁, ?_⟩
        have e : (k₂ * k₁) * g * (k₂ * k₁)⁻¹ = k₂ * (k₁ * g * k₁⁻¹) * k₂⁻¹ := by group
        rw [e]; exact ⟨hp₂, hG₂⟩
    · obtain ⟨k₂, hk₂, hp₂, hG₂⟩ := stepA hn _ hMi hp₁ hG hc
      refine ⟨k₂ * k₁, (isoGrp _).mul_mem hk₂ hk₁, ?_⟩
      have e : (k₂ * k₁) * g * (k₂ * k₁)⁻¹ = k₂ * (k₁ * g * k₁⁻¹) * k₂⁻¹ := by group
      rw [e]; exact ⟨hp₂, hG₂⟩
  · exact ⟨k₁, hk₁, hp₁, hG⟩

theorem pivot_exists (n : ℕ) (hn : 2 ≤ n) (K : Type) [Field K]
    (g : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) (hgi : g ∈ isoGrp (StatedQuadPlus (n + 1) K))
    (hgZ : g ∉ StatedScalars (Fin (n + 1) ⊕ Fin (n + 1)) K) :
    ∃ k ∈ isoGrp (StatedQuadPlus (n + 1) K),
      ((k * g * k⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
        Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1 ∧
      ((Odd n ∧ (2 : K) ≠ 0) →
        schurP n ((k * g * k⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
          Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) ≠ (-1 : K) • 1) := by
  by_cases h : Odd n ∧ (2 : K) ≠ 0
  · obtain ⟨k, hk, hp, hs⟩ := pivot_not_minus_one n hn h.1 K h.2 g hgi hgZ
    exact ⟨k, hk, hp, fun _ => hs⟩
  · obtain ⟨k, hk, hp⟩ := exists_pivot_one (by omega) g hgi hgZ
    exact ⟨k, hk, hp, fun h' => absurd h' h⟩

end CFSG.LeanEval.Ore
