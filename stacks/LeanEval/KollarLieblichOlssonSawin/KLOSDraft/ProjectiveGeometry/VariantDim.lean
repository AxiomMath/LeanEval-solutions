module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.VariantInduction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.VariantZariski

set_option maxSynthPendingDepth 3

/-!
# Dimension count and images of good lines (KLOS 2.2.18)
-/

@[expose] public noncomputable section

namespace KLOS.Variant

open Module Projectivization
open scoped LinearAlgebra.Projectivization Classical

variable {k₁ V₁ k₂ V₂ : Type*} [Field k₁] [AddCommGroup V₁] [Module k₁ V₁] [Field k₂]
  [AddCommGroup V₂] [Module k₂ V₂]

namespace Cfg

variable {C : Cfg k₁ V₁ k₂ V₂} [Infinite k₁] [Infinite k₂] [FiniteDimensional k₁ V₁]
  [FiniteDimensional k₂ V₂]

/-- Admissible tuples can be extended (KLOS Z3(a)). -/
def Ext (C : Cfg k₁ V₁ k₂ V₂) : Prop :=
  ∀ (D : ℕ → ℙ k₁ V₁) (s : ℕ), C.Adm D s → (∀ i ≤ s, ∃ Y, GoodL C.L (D i) Y) →
    finrank k₁ (spn D s) < finrank k₁ V₁ →
    ∃ X : ℙ k₁ V₁, ¬ X.submodule ≤ spn D s ∧ ∀ i ≤ s, GoodL C.L (D i) X

theorem chain_exists (hext : C.Ext) {D : ℕ → ℙ k₁ V₁} {s : ℕ} (hs : 1 ≤ s) (hD : C.Adm D s) :
    ∀ k, s + k + 1 ≤ finrank k₁ V₁ → ∃ D' : ℕ → ℙ k₁ V₁, C.Adm D' (s + k) ∧ ∀ i ≤ s, D' i = D i := by
  intro k
  induction k with
  | zero => intro _; exact ⟨D, hD, fun _ _ => rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨D', hD', hagree⟩ := ih (by omega)
    have hY : ∀ i ≤ s + k, ∃ Y, GoodL C.L (D' i) Y := by
      intro i hi
      by_cases h0 : i = 0
      · exact ⟨D' 1, hD'.good (by omega) (by omega) (by omega)⟩
      · exact ⟨D' 0, hD'.good (by omega) (by omega) (by omega)⟩
    obtain ⟨X, hXs, hXg⟩ := hext D' (s + k) hD' hY (by rw [hD'.finrank_spn]; omega)
    refine ⟨Function.update D' (s + k + 1) X, ?_, fun i hi => ?_⟩
    · have e : ∀ i ≤ s + k, Function.update D' (s + k + 1) X i = D' i := fun i hi =>
        Function.update_of_ne (by omega) _ _
      have eX : Function.update D' (s + k + 1) X (s + k + 1) = X := Function.update_self ..
      refine adm_of C ?_ ?_
      · intro i hi j hj hij
        by_cases hin : i = s + k + 1
        · rw [hin, eX, e j (by omega)]; exact (hXg j (by omega)).symm
        · by_cases hjn : j = s + k + 1
          · rw [hjn, eX, e i (by omega)]; exact hXg i (by omega)
          · rw [e i (by omega), e j (by omega)]; exact hD'.good (by omega) (by omega) hij
      · have hsp : spn (Function.update D' (s + k + 1) X) (s + k) = spn D' (s + k) := by
          apply le_antisymm
          · exact spn_le fun i hi => by rw [e i hi]; exact le_spn hi
          · exact spn_le fun i hi => by
              have := le_spn (D := Function.update D' (s + k + 1) X) hi
              rwa [e i hi] at this
        have h1 := finrank_sup_point_of_not_le hXs
        have h2 : spn (Function.update D' (s + k + 1) X) (s + k + 1) = spn D' (s + k) ⊔ X.submodule := by
          rw [spn_succ, hsp, eX]
        change s + k + 1 + 1 ≤ finrank k₁ (spn (Function.update D' (s + k + 1) X) (s + k + 1))
        rw [h2]
        have := hD'.finrank_spn
        omega
    · rw [Function.update_of_ne (by omega), hagree i hi]

theorem dim_ineq (hext : C.Ext) {p q : ℙ k₁ V₁} (hpq : GoodL C.L p q)
    (hd : 2 ≤ finrank k₁ V₁) :
    finrank k₁ V₁ + finrank k₂ (C.T (ln p q)) ≤ finrank k₂ V₂ + 2 := by
  let D0 : ℕ → ℙ k₁ V₁ := fun i => if i = 0 then p else q
  have hD0 : C.Adm D0 1 := by
    refine ⟨?_, ?_⟩
    · intro i hi j hj hij
      have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [D0] using hpq
      · simpa [D0] using hpq.symm
    · rw [spn_succ, spn_zero]
      have := finrank_ln hpq.1
      simpa [D0, ln] using this
  obtain ⟨m, hm⟩ : ∃ m, finrank k₁ V₁ = m + 2 := ⟨finrank k₁ V₁ - 2, by omega⟩
  obtain ⟨D', hD', hagree⟩ := chain_exists hext (le_refl 1) hD0 m (by omega)
  have h0 : D' 0 = p := by rw [hagree 0 (by omega)]; simp [D0]
  have h1 : D' 1 = q := by rw [hagree 1 (by omega)]; simp [D0]
  have hW := finrank_W (1 + m) hD'
  rw [show 1 + m = m + 1 by omega, Finset.sum_range_succ'] at hW
  have hle : 2 * m ≤ ∑ i ∈ Finset.range m,
      finrank k₂ (C.T (ln (D' (i + 1)) (D' (i + 1 + 1)))) := by
    calc 2 * m = ∑ _i ∈ Finset.range m, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i hi => C.two_le_finrank_T
        (hD'.good (by have := Finset.mem_range.1 hi; omega) (by have := Finset.mem_range.1 hi; omega)
          (by omega))
  have hWle : finrank k₂ (C.W D' (m + 1)) ≤ finrank k₂ V₂ := Submodule.finrank_le _
  rw [h0, h1] at hW
  rw [hm]
  omega

end Cfg

end KLOS.Variant

end
