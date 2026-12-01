module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZLo1
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
The functional `φ` of `split_exists3_four_lo` (field-generic; needs only `2 ≠ 0`).
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Module

universe u v

variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]

theorem exists_l_lo [FiniteDimensional F V] (h2 : (2 : F) ≠ 0) (M : V →ₗ[F] V)
    (hI : finrank F (LinearMap.range M) = 2) (u c0 : V) (hu : u ∉ LinearMap.range M) (ha : M u ≠ 0)
    (hc1 : c0 ∈ LinearMap.range M → c0 ∉ Submodule.span F ({M u} : Set V))
    (hc2 : c0 ∉ LinearMap.range M → c0 ∉ LinearMap.range M ⊔ Submodule.span F ({u} : Set V))
    (hK : ¬ LinearMap.ker M ≤ Submodule.span F ({M u, u - c0} : Set V)) :
    ∃ φ : V →ₗ[F] F, φ u = 1 ∧ φ (M u) = 0 ∧ φ c0 = 1 ∧ (∃ b ∈ LinearMap.range M, φ b ≠ 0) ∧
      ∃ k ∈ LinearMap.ker M, φ k ≠ 0 := by
  set a := M u with hadef
  have haI : a ∈ LinearMap.range M := ⟨u, rfl⟩
  have hu0 : u ≠ 0 := fun h => hu (by rw [h]; exact Submodule.zero_mem _)
  have hP1 : ∀ s α : F, s • a + α • u ∈ LinearMap.range M → α = 0 := by
    intro s α h
    by_contra hα
    apply hu
    have h1 : α • u ∈ LinearMap.range M := by
      have := Submodule.sub_mem _ h (Submodule.smul_mem _ s haI)
      simpa using this
    have := Submodule.smul_mem _ α⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at this
  have hau : a ∉ Submodule.span F ({u} : Set V) := by
    intro h
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h
    by_cases hs0 : s = 0
    · apply ha; rw [← hs, hs0, zero_smul]
    · apply hu
      have := Submodule.smul_mem _ s⁻¹ haI
      rwa [← hs, smul_smul, inv_mul_cancel₀ hs0, one_smul] at this
  -- membership of range elements in span {a, u}
  have hspan_au : ∀ x ∈ LinearMap.range M, x ∈ Submodule.span F ({a, u} : Set V) →
      x ∈ Submodule.span F ({a} : Set V) := by
    intro x hx hx'
    obtain ⟨s, α, rfl⟩ := mem_span2.1 hx'
    have := hP1 s α hx
    subst this
    simp only [zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  -- the `K` part when the kernel lies in `span {c0, a, u}`
  have hKin : ∀ g : V →ₗ[F] F, g c0 = 1 → g a = 0 → g u = 1 →
      LinearMap.ker M ≤ Submodule.span F ({c0, a, u} : Set V) →
      ∃ k ∈ LinearMap.ker M, g k ≠ 0 := by
    intro g g1 g2 g3 hle
    obtain ⟨k, hk, hkS⟩ := Set.not_subset.1 hK
    refine ⟨k, hk, fun h0 => hkS ?_⟩
    obtain ⟨γ, s, α, rfl⟩ := mem_span3.1 (hle hk)
    simp only [map_add, map_smul, g1, g2, g3, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h0
    have hγ : γ = -α := by linear_combination h0
    subst hγ
    exact mem_span2.2 ⟨s, α, by simp only [smul_sub, neg_smul]; abel⟩
  by_cases hc : c0 ∈ LinearMap.range M
  · have hc1' := hc1 hc
    have hx : c0 ∉ Submodule.span F ({a, u} : Set V) := fun h => hc1' (hspan_au _ hc h)
    by_cases hKP : LinearMap.ker M ≤ Submodule.span F ({c0, a, u} : Set V)
    · obtain ⟨g, g1, g2, g3⟩ := prescribe3 (s := (1 : F)) (t := 0) (r := 1) hu0 hau hx
      refine ⟨g, g3, g2, g1, ⟨c0, hc, by rw [g1]; exact one_ne_zero⟩, hKin g g1 g2 g3 hKP⟩
    · obtain ⟨k, hk, hkP⟩ := Set.not_subset.1 hKP
      obtain ⟨g, g0, g1, g2, g3⟩ := prescribe4 (s := (1 : F)) (t := 1) (r := 0) (q := 1) hu0 hau hx hkP
      exact ⟨g, g3, g2, g1, ⟨c0, hc, by rw [g1]; exact one_ne_zero⟩,
        k, hk, by rw [g0]; exact one_ne_zero⟩
  · have hc2' := hc2 hc
    obtain ⟨b, hbI, hbS⟩ : ∃ b ∈ LinearMap.range M, b ∉ Submodule.span F ({a} : Set V) := by
      by_contra h
      push Not at h
      have hle : LinearMap.range M ≤ Submodule.span F ({a} : Set V) := h
      have := Submodule.finrank_mono hle
      have h3 : finrank F (Submodule.span F ({a} : Set V)) ≤ 1 := by
        simpa using finrank_span_le_card (R := F) ({a} : Set V)
      omega
    have hb : b ∉ Submodule.span F ({a, u} : Set V) := fun h => hbS (hspan_au _ hbI h)
    have hc0 : c0 ∉ Submodule.span F ({b, a, u} : Set V) := by
      intro h
      apply hc2'
      obtain ⟨β, s, α, rfl⟩ := mem_span3.1 h
      refine Submodule.mem_sup.2 ⟨β • b + s • a, ?_, α • u, ?_, by rw [add_assoc]⟩
      · exact Submodule.add_mem _ (Submodule.smul_mem _ _ hbI) (Submodule.smul_mem _ _ haI)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    by_cases hKP : LinearMap.ker M ≤ Submodule.span F ({c0, a, u} : Set V)
    · obtain ⟨g, g1, g2, g3, g4⟩ := prescribe4 (x := c0) (y := b) (z := a) (w := u)
        (s := (1 : F)) (t := 1) (r := 0) (q := 1) hu0 hau hb hc0
      exact ⟨g, g4, g3, g1, ⟨b, hbI, by rw [g2]; exact one_ne_zero⟩, hKin g g1 g3 g4 hKP⟩
    · obtain ⟨k, hk, hkP⟩ := Set.not_subset.1 hKP
      by_cases hkQ : k ∈ Submodule.span F ({c0, b, a, u} : Set V)
      · obtain ⟨γ, t, s, α, rfl⟩ := mem_span4.1 hkQ
        have ht : t ≠ 0 := by
          intro ht
          apply hkP
          exact mem_span3.2 ⟨γ, s, α, by rw [ht]; simp⟩
        by_cases h1 : γ + t * 1 + α = 0
        · obtain ⟨g, g1, g2, g3, g4⟩ := prescribe4 (x := c0) (y := b) (z := a) (w := u)
            (s := (1 : F)) (t := -1) (r := 0) (q := 1) hu0 hau hb hc0
          refine ⟨g, g4, g3, g1, ⟨b, hbI, by rw [g2]; simp⟩, _, hk, ?_⟩
          simp only [map_add, map_smul, g1, g2, g3, g4, smul_eq_mul, mul_one, mul_zero, add_zero]
          intro h0
          apply mul_ne_zero h2 ht
          linear_combination (-1 : F) * h0 + h1
        · obtain ⟨g, g1, g2, g3, g4⟩ := prescribe4 (x := c0) (y := b) (z := a) (w := u)
            (s := (1 : F)) (t := 1) (r := 0) (q := 1) hu0 hau hb hc0
          refine ⟨g, g4, g3, g1, ⟨b, hbI, by rw [g2]; exact one_ne_zero⟩, _, hk, ?_⟩
          simp only [map_add, map_smul, g1, g2, g3, g4, smul_eq_mul, mul_one, mul_zero, add_zero]
          exact fun h0 => h1 (by linear_combination h0)
      · obtain ⟨g, g0, g1, g2, g3, g4⟩ := prescribe5 (x := k) (y := c0) (z := b) (w := a) (v := u)
          (s := (1 : F)) (t := 1) (r := 1) (q := 0) (p := 1) hu0 hau hb hc0 hkQ
        exact ⟨g, g4, g3, g1, ⟨b, hbI, by rw [g2]; exact one_ne_zero⟩, k, hk,
          by rw [g0]; exact one_ne_zero⟩

end CFSG.LeanEval.Ore.F3
