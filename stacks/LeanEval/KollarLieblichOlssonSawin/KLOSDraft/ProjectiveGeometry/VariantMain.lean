module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.VariantMutate

set_option maxSynthPendingDepth 3

/-!
# The injectivity statement `H(s)` (KLOS 2.2.7, repaired proof)
-/

@[expose] public noncomputable section

namespace KLOS.Variant

open Module Projectivization
open scoped LinearAlgebra.Projectivization Classical

variable {k₁ V₁ k₂ V₂ : Type*} [Field k₁] [AddCommGroup V₁] [Module k₁ V₁] [Field k₂]
  [AddCommGroup V₂] [Module k₂ V₂]

namespace Cfg

variable (C : Cfg k₁ V₁ k₂ V₂)

/-- The statement `H(n)`: a `D`-good `Q` whose image lies in `W_n(D)` lies in the span of `D`. -/
def H (n : ℕ) : Prop :=
  ∀ (D : ℕ → ℙ k₁ V₁) (Q : ℙ k₁ V₁), C.Adm D n → C.GoodAll D n Q →
    (C.φ Q).submodule ≤ C.W D n → Q.submodule ≤ spn D n

variable [Infinite k₁] [Infinite k₂] [FiniteDimensional k₁ V₁] [FiniteDimensional k₂ V₂]

variable {C}

theorem chain_of_adm {D : ℕ → ℙ k₁ V₁} {n : ℕ} (hD : C.Adm D n) :
    ∀ t < n, GoodL C.L (D t) (D (t + 1)) := fun t ht => hD.good (by omega) (by omega) (by omega)

/-- 2.2.10 (1). -/
theorem zero_lemma {n : ℕ} (hH : C.H n) {D : ℕ → ℙ k₁ V₁} (hD : C.Adm D (n + 1)) :
    C.T (ln (D n) (D (n + 1))) ⊓ C.W D n = (C.φ (D n)).submodule := by
  have hg := hD.good (Nat.le_succ n) le_rfl (Nat.ne_of_lt (Nat.lt_succ_self n))
  have hpM : (C.φ (D n)).submodule ≤ C.T (ln (D n) (D (n + 1))) ⊓ C.W D n :=
    le_inf (C.phi_le_T hg.2 (left_le_ln _ _))
      (C.phi_le_W (chain_of_adm hD.trunc) (le_refl n))
  apply le_antisymm _ hpM
  by_contra hne
  set l := ln (D n) (D (n + 1)) with hl
  set M := C.T l ⊓ C.W D n with hM
  have h2 : 2 ≤ finrank k₂ M := by
    have h1 : 1 ≤ finrank k₂ M := by
      have := Submodule.finrank_mono hpM
      rw [finrank_submodule] at this; exact this
    by_contra hlt
    have : finrank k₂ M = 1 := by omega
    exact hne (by
      rw [Submodule.eq_of_le_of_finrank_eq hpM (by rw [finrank_submodule, this])])
  have hS : (C.φ.symm '' projPoints M).Infinite :=
    (infinite_projPoints h2).image C.φ.symm.injective.injOn
  set E : Finset (ℙ k₁ V₁) := (Finset.range n).image D with hE
  have hE' : ∀ A ∈ E, ¬ A.submodule ≤ l ∧ ∃ X0 : ℙ k₁ V₁, X0.submodule ≤ l ∧ GoodL C.L A X0 := by
    intro A hA
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hA
    have hh' := Finset.mem_range.1 hh
    exact ⟨hD.not_le_ln (by omega) (by omega) le_rfl (by omega) (by omega), D (n + 1),
      right_le_ln _ _, hD.good (by omega) le_rfl (by omega)⟩
  have hfin := C.finite_bad (m := l) (C.hL _ hg.2) E hE'
  obtain ⟨U, hUS, hUF⟩ := (hS.diff (Set.finite_singleton (D n) |>.union hfin)).nonempty
  obtain ⟨ρ, hρM, rfl⟩ := hUS
  have hρl : (C.φ.symm ρ).submodule ≤ l := C.symm_le_of_le_T hg.2 (hρM.trans inf_le_left)
  have hρn : C.φ.symm ρ ≠ D n := fun h => hUF (Or.inl h)
  have hgood : ∀ A ∈ E, GoodL C.L A (C.φ.symm ρ) := fun A hA => by
    by_contra hc; exact hUF (Or.inr ⟨hρl, A, hA, hc⟩)
  have hln : ln (D n) (C.φ.symm ρ) = l := ln_eq_of_le_ln hg.1 hρl hρn
  have hGall : C.GoodAll D n (C.φ.symm ρ) := by
    intro i hi
    rcases Nat.lt_or_ge i n with h | h
    · exact hgood _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 h, rfl⟩)
    · obtain rfl : i = n := by omega
      exact ⟨hρn.symm, by rw [hln]; exact hg.2⟩
  have := hH D (C.φ.symm ρ) hD.trunc hGall (by simpa using hρM.trans inf_le_right)
  apply hD.not_le_spn
  have h3 : (D (n + 1)).submodule ≤ ln (D n) (C.φ.symm ρ) := by rw [hln]; exact right_le_ln _ _
  exact h3.trans (sup_le (le_spn le_rfl) this)

theorem finrank_W_succ {n : ℕ} (hH : C.H n) {D : ℕ → ℙ k₁ V₁} (hD : C.Adm D (n + 1)) :
    finrank k₂ (C.W D (n + 1)) + 1 =
      finrank k₂ (C.W D n) + finrank k₂ (C.T (ln (D n) (D (n + 1)))) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (C.W D n) (C.T (ln (D n) (D (n + 1))))
  rw [inf_comm (C.W D n), zero_lemma hH hD, finrank_submodule] at h
  rw [W_succ]
  omega

theorem phi_not_le_W {n : ℕ} (hH : C.H n) {D : ℕ → ℙ k₁ V₁} (hD : C.Adm D (n + 1)) :
    ¬ (C.φ (D (n + 1))).submodule ≤ C.W D n := by
  intro h
  have hg := hD.good (Nat.le_succ n) le_rfl (Nat.ne_of_lt (Nat.lt_succ_self n))
  have h1 : (C.φ (D (n + 1))).submodule ≤ C.T (ln (D n) (D (n + 1))) ⊓ C.W D n :=
    le_inf (C.phi_le_T hg.2 (right_le_ln _ _)) h
  rw [zero_lemma hH hD] at h1
  exact hg.1 (C.φ.injective (submodule_le_submodule_iff.1 h1)).symm

end Cfg

end KLOS.Variant

end
