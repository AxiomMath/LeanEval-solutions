module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.VariantStep

set_option maxSynthPendingDepth 3

/-!
# Proof of `H(s)` by induction (KLOS 2.2.7)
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

/-- Steps (3)–(5): the situation `φ(D_{n+2}) ∈ ⟨W_{n+1}, φ(Q)⟩` is contradictory. -/
theorem step_core {n : ℕ} (hIH : ∀ t ≤ n + 1, C.H t) {D : ℕ → ℙ k₁ V₁} {Q : ℙ k₁ V₁}
    (hD : C.Adm D (n + 2)) (hQg : C.GoodAll D (n + 2) Q)
    (hQs : ¬ Q.submodule ≤ spn D (n + 2))
    (hQW : ¬ (C.φ Q).submodule ≤ C.W D (n + 1))
    (hc : (C.φ (D (n + 2))).submodule ≤ C.W D (n + 1) ⊔ (C.φ Q).submodule) : False := by
  have hDn1 : C.Adm D (n + 1) := hD.trunc
  have hab := hD.good (show n ≤ n + 2 by omega) (show n + 1 ≤ n + 2 by omega) (by omega)
  have hac := hD.good (show n ≤ n + 2 by omega) (show n + 2 ≤ n + 2 by omega) (by omega)
  have hbc := hD.good (show n + 1 ≤ n + 2 by omega) (show n + 2 ≤ n + 2 by omega) (by omega)
  have hcQ := hQg (n + 2) le_rfl
  have hnc := phi_not_le_W (hIH (n + 1) le_rfl) hD
  have hWW : C.W D n ≤ C.W D (n + 1) := C.W_mono D (Nat.le_succ n)
  have hφcQ : C.φ (D (n + 2)) ≠ C.φ Q := fun e => hcQ.1 (C.φ.injective e)
  have fin2 : finrank k₂ (ln (C.φ (D (n + 2))) (C.φ Q)) = 2 := finrank_ln hφcQ
  have hf1 : finrank k₂ (ln (C.φ (D (n + 2))) (C.φ Q) ⊓ C.W D (n + 1) : Submodule k₂ V₂) = 1 := by
    have h1 := finrank_inf_ge (A := ln (C.φ (D (n + 2))) (C.φ Q)) (B := C.W D (n + 1))
      (C := C.W D (n + 1) ⊔ (C.φ Q).submodule) (sup_le (sup_le hc le_sup_right) le_sup_left)
    rw [fin2, finrank_sup_point_of_not_le hQW] at h1
    have h2 := finrank_inf_le_one fin2 (fun h => hnc ((left_le_ln _ _).trans h))
    omega
  obtain ⟨ρ, hρ⟩ := exists_point_eq hf1
  have hρℓ : ρ.submodule ≤ ln (C.φ (D (n + 2))) (C.φ Q) := by rw [hρ]; exact inf_le_left
  have hρW1 : ρ.submodule ≤ C.W D (n + 1) := by rw [hρ]; exact inf_le_right
  have hρc : ρ ≠ C.φ (D (n + 2)) := fun e => hnc (e ▸ hρW1)
  have hℓσ : ln ρ (C.φ (D (n + 2))) = ln (C.φ (D (n + 2))) (C.φ Q) :=
    eq_ln_of_le fin2 hρc hρℓ (left_le_ln _ _)
  have hφQℓ : (C.φ Q).submodule ≤ ln ρ (C.φ (D (n + 2))) := by
    rw [hℓσ]; exact right_le_ln _ _
  by_cases hρW0 : ρ.submodule ≤ C.W D n
  · -- Case A
    obtain ⟨D'', hD''⟩ : ∃ D'', D'' = Function.update D (n + 1) (D (n + 2)) := ⟨_, rfl⟩
    have e0 : ∀ i, i ≤ n → D'' i = D i := fun i hi => by
      rw [hD'']; exact Function.update_of_ne (by omega) _ _
    have e1 : D'' (n + 1) = D (n + 2) := by rw [hD'']; exact Function.update_self ..
    have hadm : C.Adm D'' (n + 1) := by
      refine adm_of C ?_ ?_
      · intro i hi j hj hij
        by_cases hin : i = n + 1
        · have hjn : j ≤ n := by omega
          rw [hin, e1, e0 j hjn]
          exact (hD.good (show j ≤ n + 2 by omega) le_rfl (by omega)).symm
        · by_cases hjn : j = n + 1
          · rw [hjn, e1, e0 i (by omega)]
            exact hD.good (show i ≤ n + 2 by omega) le_rfl (by omega)
          · rw [e0 i (by omega), e0 j (by omega)]
            exact hD.good (show i ≤ n + 2 by omega) (show j ≤ n + 2 by omega) hij
      · have h1 : spn D (n + 2) ≤ spn D'' (n + 1) ⊔ (D (n + 1)).submodule := by
          apply spn_le
          intro k hk
          by_cases hk1 : k = n + 1
          · rw [hk1]; exact le_sup_right
          · by_cases hk2 : k = n + 2
            · rw [hk2, ← e1]; exact (le_spn le_rfl).trans le_sup_left
            · rw [← e0 k (by omega)]; exact (le_spn (by omega)).trans le_sup_left
        have h2 := Submodule.finrank_mono h1
        have h3 := finrank_sup_point_le (spn D'' (n + 1)) (D (n + 1))
        have h4 := hD.finrank_spn
        omega
    have hall : C.GoodAll D'' (n + 1) Q := by
      intro i hi
      by_cases hin : i = n + 1
      · rw [hin, e1]; exact hcQ
      · rw [e0 i (by omega)]; exact hQg i (by omega)
    have hWD'' : C.W D'' (n + 1) = C.W D n ⊔ C.T (ln (D n) (D (n + 2))) := by
      have hW0 : C.W D'' n = C.W D n := by
        rw [hD'']; exact C.W_update_lt D (Nat.lt_succ_self n) _
      rw [W_succ, hW0, e0 n le_rfl, e1]
    have := hIH (n + 1) le_rfl D'' Q hadm hall (by
      rw [hWD'']
      refine hφQℓ.trans (sup_le (hρW0.trans le_sup_left) ?_)
      exact (C.phi_le_T hac.2 (right_le_ln _ _)).trans le_sup_right)
    apply hQs
    refine this.trans (spn_le fun k hk => ?_)
    by_cases hk1 : k = n + 1
    · rw [hk1, e1]; exact le_spn le_rfl
    · rw [e0 k (by omega)]; exact le_spn (by omega)
  · -- Case B
    have hfW : finrank k₂ (C.W D (n + 1)) + 1 =
        finrank k₂ (C.W D n) + finrank k₂ (C.T (ln (D n) (D (n + 1)))) :=
      finrank_W_succ (hIH n (by omega)) hDn1
    have hT'W1 : C.T (ln (D n) (D (n + 1))) ≤ C.W D (n + 1) := by rw [W_succ]; exact le_sup_right
    have hW''W1 : C.W D n ⊔ ρ.submodule ≤ C.W D (n + 1) := sup_le hWW hρW1
    have hN2 : 2 ≤ finrank k₂ (C.T (ln (D n) (D (n + 1))) ⊓ (C.W D n ⊔ ρ.submodule) :
        Submodule k₂ V₂) := by
      have h1 := finrank_inf_ge (A := C.T (ln (D n) (D (n + 1)))) (B := C.W D n ⊔ ρ.submodule)
        (C := C.W D (n + 1)) (sup_le hT'W1 hW''W1)
      rw [finrank_sup_point_of_not_le hρW0] at h1
      omega
    have hSinf : (C.φ.symm '' projPoints (C.T (ln (D n) (D (n + 1))) ⊓
        (C.W D n ⊔ ρ.submodule))).Infinite :=
      (infinite_projPoints hN2).image C.φ.symm.injective.injOn
    obtain ⟨F, hF, hmut⟩ := C.mutate hD (i := n + 1) (j := n) (by omega) (by omega) (by omega)
      {D (n + 2), Q} (by
        intro A hA
        have hA' : A = D (n + 2) ∨ A = Q := by simpa using hA
        rcases hA' with h | h
        · rw [h]
          refine ⟨hD.not_le_ln (show n + 2 ≤ n + 2 by omega) (show n ≤ n + 2 by omega)
            (show n + 1 ≤ n + 2 by omega) (by omega) (by omega), D (n + 1), right_le_ln _ _,
            (hD.good (show n + 1 ≤ n + 2 by omega) le_rfl (by omega)).symm⟩
        · rw [h]
          exact ⟨fun hle => hQs (hle.trans (ln_le_spn (by omega) (by omega))), D (n + 1),
            right_le_ln _ _, (hQg (n + 1) (by omega)).symm⟩)
    obtain ⟨X, hXS, hXF⟩ := (hSinf.diff (hF.union (Set.finite_singleton (C.φ.symm ρ)))).nonempty
    obtain ⟨ρ', hρ', rfl⟩ := hXS
    have hρ'' : ρ'.submodule ≤ C.T (ln (D n) (D (n + 1))) ⊓ (C.W D n ⊔ ρ.submodule) := hρ'
    have hXm : (C.φ.symm ρ').submodule ≤ ln (D n) (D (n + 1)) :=
      C.symm_le_of_le_T hab.2 (hρ''.trans inf_le_left)
    have hXF1 : C.φ.symm ρ' ∉ F := fun h => hXF (Or.inl h)
    have hXρ : C.φ.symm ρ' ≠ C.φ.symm ρ := fun h => hXF (Or.inr h)
    obtain ⟨hXj, hadm1, hspn1, hln1, hgood1⟩ := hmut _ hXm hXF1
    have hQX : GoodL C.L Q (C.φ.symm ρ') := hgood1 Q (by simp)
    have e1 : Function.update D (n + 1) (C.φ.symm ρ') (n + 1) = C.φ.symm ρ' :=
      Function.update_self ..
    have e2 : Function.update D (n + 1) (C.φ.symm ρ') (n + 2) = D (n + 2) :=
      Function.update_of_ne (by omega) _ _
    have hW1 : C.W (Function.update D (n + 1) (C.φ.symm ρ')) (n + 1) = C.W D (n + 1) :=
      C.W_update_succ D n _ hln1
    have hW0 : C.W (Function.update D (n + 1) (C.φ.symm ρ')) n = C.W D n :=
      C.W_update_lt D (Nat.lt_succ_self n) _
    refine C.step_core2 hIH (D := Function.update D (n + 1) (C.φ.symm ρ')) (Q := Q) (ρ := ρ)
      hadm1 ?_ (by rw [hspn1]; exact hQs) ?_ (by rw [hW0]; exact hρW0) ?_ ?_
    · intro i hi
      by_cases hin : i = n + 1
      · rw [hin, e1]; exact hQX.symm
      · by_cases hi2 : i = n + 2
        · rw [hi2, e2]; exact hcQ
        · rw [Function.update_of_ne hin]; exact hQg i (by omega)
    · rw [e2, hW1]; exact hρ
    · rw [e1, hW0]
      simpa using hρ''.trans inf_le_right
    · rw [e1]
      intro h
      apply hXρ
      have : ρ' = ρ := by simpa using h
      rw [this]

/-- **KLOS 2.2.7**: the statement `H(n)` holds for all `n`. -/
theorem H_all (n : ℕ) : C.H n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      intro D Q hD hQg hQW
      have hQW' : (C.φ Q).submodule ≤ (C.φ (D 0)).submodule := hQW
      have := C.φ.injective (submodule_le_submodule_iff.1 hQW')
      rw [this]; exact le_spn le_rfl
    | 1, _ =>
      intro D Q hD hQg hQW
      have hg := hD.good (show 0 ≤ 1 by omega) le_rfl (by omega)
      have h1 : (C.φ Q).submodule ≤ C.T (ln (D 0) (D 1)) := by
        refine hQW.trans ?_
        rw [W_succ]
        exact sup_le (C.phi_le_T hg.2 (left_le_ln _ _)) le_rfl
      have := C.le_of_phi_le_T hg.2 h1
      rw [spn_succ, spn_zero]; exact this
    | n + 2, ih =>
      intro D Q hD hQg hQW
      by_contra hQs
      have hIH : ∀ t ≤ n + 1, C.H t := fun t ht => ih t (by omega)
      have hDn1 : C.Adm D (n + 1) := hD.trunc
      have hcQ := hQg (n + 2) le_rfl
      by_cases h1 : (C.φ Q).submodule ≤ C.W D (n + 1)
      · exact hQs ((hIH (n + 1) le_rfl D Q hDn1 (fun i hi => hQg i (by omega)) h1).trans
          (spn_mono (by omega)))
      have hbc := hD.good (show n + 1 ≤ n + 2 by omega) (show n + 2 ≤ n + 2 by omega) (by omega)
      have hfW : finrank k₂ (C.W D (n + 2)) + 1 = finrank k₂ (C.W D (n + 1)) +
          finrank k₂ (C.T (ln (D (n + 1)) (D (n + 2)))) :=
        finrank_W_succ (hIH (n + 1) le_rfl) hD
      have hW2 : C.W D (n + 2) = C.W D (n + 1) ⊔ C.T (ln (D (n + 1)) (D (n + 2))) := rfl
      have hW'le : C.W D (n + 1) ⊔ (C.φ Q).submodule ≤ C.W D (n + 2) :=
        sup_le (C.W_mono D (Nat.le_succ _)) hQW
      have hTle : C.T (ln (D (n + 1)) (D (n + 2))) ≤ C.W D (n + 2) := by
        rw [hW2]; exact le_sup_right
      have hN2 : 2 ≤ finrank k₂ (C.T (ln (D (n + 1)) (D (n + 2))) ⊓
          (C.W D (n + 1) ⊔ (C.φ Q).submodule) : Submodule k₂ V₂) := by
        have h2 := finrank_inf_ge (A := C.T (ln (D (n + 1)) (D (n + 2))))
          (B := C.W D (n + 1) ⊔ (C.φ Q).submodule) (C := C.W D (n + 2)) (sup_le hTle hW'le)
        rw [finrank_sup_point_of_not_le h1] at h2
        omega
      have hSinf : (C.φ.symm '' projPoints (C.T (ln (D (n + 1)) (D (n + 2))) ⊓
          (C.W D (n + 1) ⊔ (C.φ Q).submodule))).Infinite :=
        (infinite_projPoints hN2).image C.φ.symm.injective.injOn
      obtain ⟨F, hF, hmut⟩ := C.mutate hD (i := n + 2) (j := n + 1) (by omega) (by omega)
        (by omega) {Q} (by
          intro A hA
          rw [Finset.mem_singleton] at hA
          rw [hA]
          exact ⟨fun hle => hQs (hle.trans (ln_le_spn (by omega) (by omega))), D (n + 2),
            right_le_ln _ _, hcQ.symm⟩)
      obtain ⟨X, hXS, hXF⟩ := (hSinf.diff hF).nonempty
      obtain ⟨ρ', hρ', rfl⟩ := hXS
      have hρ'' : ρ'.submodule ≤ C.T (ln (D (n + 1)) (D (n + 2))) ⊓
          (C.W D (n + 1) ⊔ (C.φ Q).submodule) := hρ'
      have hXm : (C.φ.symm ρ').submodule ≤ ln (D (n + 1)) (D (n + 2)) :=
        C.symm_le_of_le_T hbc.2 (hρ''.trans inf_le_left)
      obtain ⟨hXj, hadm1, hspn1, hln1, hgood1⟩ := hmut _ hXm hXF
      have hQX : GoodL C.L Q (C.φ.symm ρ') := hgood1 Q (by simp)
      have e1 : Function.update D (n + 2) (C.φ.symm ρ') (n + 2) = C.φ.symm ρ' :=
        Function.update_self ..
      have hW1 : C.W (Function.update D (n + 2) (C.φ.symm ρ')) (n + 1) = C.W D (n + 1) :=
        C.W_update_lt D (Nat.lt_succ_self _) _
      refine C.step_core hIH (D := Function.update D (n + 2) (C.φ.symm ρ')) (Q := Q) hadm1 ?_
        (by rw [hspn1]; exact hQs) (by rw [hW1]; exact h1) ?_
      · intro i hi
        by_cases hin : i = n + 2
        · rw [hin, e1]; exact hQX.symm
        · rw [Function.update_of_ne hin]; exact hQg i (by omega)
      · rw [e1, hW1]
        simpa using hρ''.trans inf_le_right

/-- **KLOS 2.2.17**: dimension count along an admissible chain. -/
theorem finrank_W (n : ℕ) {D : ℕ → ℙ k₁ V₁} (hD : C.Adm D n) :
    finrank k₂ (C.W D n) + n = 1 + ∑ i ∈ Finset.range n, finrank k₂ (C.T (ln (D i) (D (i + 1)))) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact finrank_submodule (C.φ (D 0))
  | succ n ih =>
    have := ih hD.trunc
    have h2 := finrank_W_succ (C.H_all n) hD
    rw [Finset.sum_range_succ]
    omega

end Cfg

end KLOS.Variant

end
