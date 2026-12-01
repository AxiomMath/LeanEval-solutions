module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.VariantTuple

set_option maxSynthPendingDepth 3

/-!
# Mutation of admissible tuples (KLOS 2.2.8–2.2.16, repaired)
-/

@[expose] public noncomputable section

namespace KLOS.Variant

open Module Projectivization
open scoped LinearAlgebra.Projectivization

variable {k₁ V₁ k₂ V₂ : Type*} [Field k₁] [AddCommGroup V₁] [Module k₁ V₁] [Field k₂]
  [AddCommGroup V₂] [Module k₂ V₂]

namespace Cfg

variable (C : Cfg k₁ V₁ k₂ V₂)

section Adm

variable [FiniteDimensional k₁ V₁] {D : ℕ → ℙ k₁ V₁} {n : ℕ}

theorem adm_of (hg : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → GoodL C.L (D i) (D j))
    (hf : n + 1 ≤ finrank k₁ (spn D n)) : C.Adm D n :=
  ⟨hg, le_antisymm (finrank_spn_le D n) hf⟩

section AdmDot

variable {C}

theorem Adm.good (hD : C.Adm D n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) :
    GoodL C.L (D i) (D j) := hD.1 i hi j hj hij

theorem Adm.finrank_spn (hD : C.Adm D n) : finrank k₁ (spn D n) = n + 1 := hD.2

theorem Adm.trunc (hD : C.Adm D (n + 1)) : C.Adm D n := by
  refine adm_of C (fun i hi j hj hij => hD.1 i (by omega) j (by omega) hij) ?_
  have h1 := hD.2
  rw [spn_succ] at h1
  have := Submodule.finrank_add_le_finrank_add_finrank (spn D n) (D (n + 1)).submodule
  rw [finrank_submodule] at this
  omega

theorem Adm.not_le_ln (hD : C.Adm D n) {h i j : ℕ} (hh : h ≤ n) (hi : i ≤ n) (hj : j ≤ n)
    (hhi : h ≠ i) (hhj : h ≠ j) : ¬ (D h).submodule ≤ ln (D i) (D j) := by
  intro hle
  refine not_le_spnS hD.2 (S := {i, j}) hh ?_ (hle.trans ?_)
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_erase, Finset.mem_range]
    omega
  · exact sup_le (le_spnS (by simp)) (le_spnS (by simp))

theorem Adm.not_le_spn (hD : C.Adm D (n + 1)) : ¬ (D (n + 1)).submodule ≤ spn D n := by
  refine not_le_spnS hD.2 (S := Finset.range (n + 1)) (le_refl _) ?_
  intro x hx
  rw [Finset.mem_erase, Finset.mem_range]
  rw [Finset.mem_range] at hx
  omega

end AdmDot

theorem finite_bad {m : Submodule k₁ V₁} (hm : finrank k₁ m = 2) (E : Finset (ℙ k₁ V₁))
    (hE : ∀ A ∈ E, ¬ A.submodule ≤ m ∧ ∃ X0 : ℙ k₁ V₁, X0.submodule ≤ m ∧ GoodL C.L A X0) :
    {X : ℙ k₁ V₁ | X.submodule ≤ m ∧ ∃ A ∈ E, ¬ GoodL C.L A X}.Finite := by
  refine (Set.Finite.biUnion E.finite_toSet
    (fun A hA => C.hcof A m hm (hE A hA).1 (hE A hA).2)).subset ?_
  rintro X ⟨hX, A, hA, hg⟩
  exact Set.mem_biUnion hA ⟨hX, hg⟩

theorem mutate (hD : C.Adm D n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j)
    (E : Finset (ℙ k₁ V₁))
    (hE : ∀ A ∈ E, ¬ A.submodule ≤ ln (D j) (D i) ∧
      ∃ X0 : ℙ k₁ V₁, X0.submodule ≤ ln (D j) (D i) ∧ GoodL C.L A X0) :
    ∃ F : Set (ℙ k₁ V₁), F.Finite ∧ ∀ X : ℙ k₁ V₁, X.submodule ≤ ln (D j) (D i) → X ∉ F →
      X ≠ D j ∧ C.Adm (Function.update D i X) n ∧ spn (Function.update D i X) n = spn D n ∧
      ln (D j) X = ln (D j) (D i) ∧ ∀ A ∈ E, GoodL C.L A X := by
  classical
  have hgji := hD.good hj hi hij.symm
  have hm : finrank k₁ (ln (D j) (D i)) = 2 := C.hL _ hgji.2
  set m := ln (D j) (D i) with hmdef
  let E' : Finset (ℙ k₁ V₁) :=
    E ∪ (((Finset.range (n + 1)).filter fun h => h ≠ i ∧ h ≠ j).image D)
  have hmemE' : ∀ b, b ≤ n → b ≠ i → b ≠ j → D b ∈ E' := fun b hb hbi hbj =>
    Finset.mem_union_right _ (Finset.mem_image.2
      ⟨b, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hbi, hbj⟩, rfl⟩)
  have hE' : ∀ A ∈ E', ¬ A.submodule ≤ m ∧ ∃ X0 : ℙ k₁ V₁, X0.submodule ≤ m ∧ GoodL C.L A X0 := by
    intro A hA
    rcases Finset.mem_union.1 hA with hA | hA
    · exact hE A hA
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨hhn, hhi, hhj⟩ := Finset.mem_filter.1 hh
      have hhn' : h ≤ n := by have := Finset.mem_range.1 hhn; omega
      exact ⟨hD.not_le_ln hhn' hj hi hhj hhi, D i, right_le_ln _ _, hD.good hhn' hi hhi⟩
  refine ⟨{D j} ∪ {X | X.submodule ≤ m ∧ ∃ A ∈ E', ¬ GoodL C.L A X},
    (Set.finite_singleton _).union (C.finite_bad hm E' hE'), ?_⟩
  intro X hXm hXF
  have hXj : X ≠ D j := fun h => hXF (Or.inl h)
  have hgood : ∀ A ∈ E', GoodL C.L A X := fun A hA => by
    by_contra hc; exact hXF (Or.inr ⟨hXm, A, hA, hc⟩)
  have hln : ln (D j) X = m := ln_eq_of_le_ln hgji.1 hXm hXj
  have hGjX : GoodL C.L (D j) X := ⟨hXj.symm, by rw [hln]; exact hgji.2⟩
  have hspn : spn (Function.update D i X) n = spn D n := by
    apply le_antisymm
    · apply spn_le; intro k hk
      by_cases hki : k = i
      · rw [hki, Function.update_self]; exact hXm.trans (ln_le_spn hj hi)
      · rw [Function.update_of_ne hki]; exact le_spn hk
    · apply spn_le; intro k hk
      by_cases hki : k = i
      · have h1 : (D k).submodule ≤ ln (D j) X := by
          rw [hln, hki]; exact right_le_ln _ _
        refine h1.trans (sup_le ?_ ?_)
        · have := le_spn (D := Function.update D i X) hj
          rwa [Function.update_of_ne hij.symm] at this
        · have := le_spn (D := Function.update D i X) hi
          rwa [Function.update_self] at this
      · have := le_spn (D := Function.update D i X) hk
        rwa [Function.update_of_ne hki] at this
  have hadm : C.Adm (Function.update D i X) n := by
    refine ⟨?_, by rw [hspn]; exact hD.2⟩
    intro a ha b hb hab
    by_cases hai : a = i
    · have hbi : b ≠ i := fun h => hab (hai.trans h.symm)
      rw [hai, Function.update_self, Function.update_of_ne hbi]
      by_cases hbj : b = j
      · rw [hbj]; exact hGjX.symm
      · exact (hgood _ (hmemE' b hb hbi hbj)).symm
    · by_cases hbi : b = i
      · rw [hbi, Function.update_self, Function.update_of_ne hai]
        by_cases haj : a = j
        · rw [haj]; exact hGjX
        · exact hgood _ (hmemE' a ha hai haj)
      · rw [Function.update_of_ne hai, Function.update_of_ne hbi]
        exact hD.good ha hb hab
  exact ⟨hXj, hadm, hspn, hln, fun A hA => hgood A (Finset.mem_union_left _ hA)⟩

end Adm

end Cfg

end KLOS.Variant

end
