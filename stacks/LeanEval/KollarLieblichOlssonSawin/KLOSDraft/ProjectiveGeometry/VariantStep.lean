module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.VariantMain

set_option maxSynthPendingDepth 3

/-!
# Steps (6)–(9) of the proof of `H(s)` (KLOS 2.2.7, repaired)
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

/-- Steps (5)–(9): the configuration with the point `ρ` leads to a contradiction. -/
theorem step_core2 {n : ℕ} (hIH : ∀ t ≤ n + 1, C.H t) {D : ℕ → ℙ k₁ V₁} {Q : ℙ k₁ V₁}
    {ρ : ℙ k₂ V₂} (hD : C.Adm D (n + 2)) (hQg : C.GoodAll D (n + 2) Q)
    (hQs : ¬ Q.submodule ≤ spn D (n + 2))
    (hρ : ρ.submodule = ln (C.φ (D (n + 2))) (C.φ Q) ⊓ C.W D (n + 1))
    (hρ0 : ¬ ρ.submodule ≤ C.W D n)
    (he : (C.φ (D (n + 1))).submodule ≤ C.W D n ⊔ ρ.submodule)
    (hne : C.φ (D (n + 1)) ≠ ρ) : False := by
  have hDn1 : C.Adm D (n + 1) := hD.trunc
  have hab := hD.good (show n ≤ n + 2 by omega) (show n + 1 ≤ n + 2 by omega) (by omega)
  have hbc := hD.good (show n + 1 ≤ n + 2 by omega) (show n + 2 ≤ n + 2 by omega) (by omega)
  have hcQ := hQg (n + 2) le_rfl
  have hz1 := zero_lemma (hIH (n + 1) le_rfl) hD
  have hnb := phi_not_le_W (hIH n (by omega)) hDn1
  have hnc := phi_not_le_W (hIH (n + 1) le_rfl) hD
  have hWW : C.W D n ≤ C.W D (n + 1) := C.W_mono D (Nat.le_succ n)
  have hφcQ : C.φ (D (n + 2)) ≠ C.φ Q := fun e => hcQ.1 (C.φ.injective e)
  have hρℓ : ρ.submodule ≤ ln (C.φ (D (n + 2))) (C.φ Q) := by rw [hρ]; exact inf_le_left
  have hρW1 : ρ.submodule ≤ C.W D (n + 1) := by rw [hρ]; exact inf_le_right
  have hρc : ρ ≠ C.φ (D (n + 2)) := fun e => hnc (e ▸ hρW1)
  have hℓσ : ln ρ (C.φ (D (n + 2))) = ln (C.φ (D (n + 2))) (C.φ Q) :=
    eq_ln_of_le (finrank_ln hφcQ) hρc hρℓ (left_le_ln _ _)
  -- the point `R0`
  have fin2 : finrank k₂ (ln (C.φ (D (n + 1))) ρ) = 2 := finrank_ln hne
  have hℓb_le : ln (C.φ (D (n + 1))) ρ ≤ C.W D n ⊔ ρ.submodule := sup_le he le_sup_right
  have hf1 : finrank k₂ (ln (C.φ (D (n + 1))) ρ ⊓ C.W D n : Submodule k₂ V₂) = 1 := by
    have h1 := finrank_inf_ge (A := ln (C.φ (D (n + 1))) ρ) (B := C.W D n)
      (C := C.W D n ⊔ ρ.submodule) (sup_le hℓb_le le_sup_left)
    rw [fin2, finrank_sup_point_of_not_le hρ0] at h1
    have h2 := finrank_inf_le_one fin2 (fun h => hnb ((left_le_ln _ _).trans h))
    omega
  obtain ⟨R0, hR0⟩ := exists_point_eq hf1
  have hR0W : R0.submodule ≤ C.W D n := by rw [hR0]; exact inf_le_right
  have hR0ℓ : R0.submodule ≤ ln (C.φ (D (n + 1))) ρ := by rw [hR0]; exact inf_le_left
  have hR0b : R0 ≠ C.φ (D (n + 1)) := fun e => hnb (e ▸ hR0W)
  have hR0ρ : R0 ≠ ρ := fun e => hρ0 (e ▸ hR0W)
  have hℓb_eq : ln R0 (C.φ (D (n + 1))) = ln (C.φ (D (n + 1))) ρ :=
    eq_ln_of_le fin2 hR0b hR0ℓ (left_le_ln _ _)
  have hR0Ts : ¬ R0.submodule ≤ C.T (ln (D (n + 1)) (D (n + 2))) := by
    intro h
    have h1 : R0.submodule ≤ C.T (ln (D (n + 1)) (D (n + 2))) ⊓ C.W D (n + 1) :=
      le_inf h (hR0W.trans hWW)
    rw [hz1] at h1
    exact hR0b (submodule_le_submodule_iff.1 h1)
  have hR0ℓσ : ¬ R0.submodule ≤ ln (C.φ (D (n + 2))) (C.φ Q) := by
    intro h
    have h1 : R0.submodule ≤ ln (C.φ (D (n + 2))) (C.φ Q) ⊓ C.W D (n + 1) :=
      le_inf h (hR0W.trans hWW)
    rw [← hρ] at h1
    exact hR0ρ (submodule_le_submodule_iff.1 h1)
  -- the plane `Π` and the space `Λ`
  set Ts := C.T (ln (D (n + 1)) (D (n + 2))) with hTs
  set ℓσ := ln (C.φ (D (n + 2))) (C.φ Q) with hℓσdef
  have hfℓσ : finrank k₂ ℓσ = 2 := finrank_ln hφcQ
  have hP : finrank k₂ (ℓσ ⊔ R0.submodule : Submodule k₂ V₂) = 3 := by
    have := finrank_sup_point_of_not_le hR0ℓσ
    omega
  have hΛ : finrank k₂ (Ts ⊔ R0.submodule : Submodule k₂ V₂) = finrank k₂ Ts + 1 :=
    finrank_sup_point_of_not_le hR0Ts
  have hφbTs : (C.φ (D (n + 1))).submodule ≤ Ts := C.phi_le_T hbc.2 (left_le_ln _ _)
  have hφcTs : (C.φ (D (n + 2))).submodule ≤ Ts := C.phi_le_T hbc.2 (right_le_ln _ _)
  have hρΛ : ρ.submodule ≤ Ts ⊔ R0.submodule := by
    have h1 : ρ.submodule ≤ ln R0 (C.φ (D (n + 1))) := by
      rw [hℓb_eq]; exact right_le_ln _ _
    exact h1.trans (sup_le (le_sup_right) (hφbTs.trans le_sup_left))
  have hℓσΛ : ℓσ ≤ Ts ⊔ R0.submodule := by
    rw [← hℓσ]; exact sup_le hρΛ (hφcTs.trans le_sup_left)
  have hPΛ : ℓσ ⊔ R0.submodule ≤ Ts ⊔ R0.submodule := sup_le hℓσΛ le_sup_right
  have hM2 : 2 ≤ finrank k₂ (Ts ⊓ (ℓσ ⊔ R0.submodule) : Submodule k₂ V₂) := by
    have := finrank_inf_ge (A := Ts) (B := ℓσ ⊔ R0.submodule) (C := Ts ⊔ R0.submodule)
      (sup_le le_sup_left hPΛ)
    omega
  set M : Submodule k₂ V₂ := Ts ⊓ (ℓσ ⊔ R0.submodule) with hMdef
  have hR0M : ¬ R0.submodule ≤ M := fun h => hR0Ts (h.trans inf_le_left)
  have hMTs : M ≤ Ts := inf_le_left
  have hMP : M ≤ ℓσ ⊔ R0.submodule := inf_le_right
  -- Step (7): slide `D_{n+1}` along the line `D_{n+1} D_{n+2}` into `φ⁻¹ M`.
  have hSinf : (C.φ.symm '' projPoints M).Infinite :=
    (infinite_projPoints (by omega : 2 ≤ finrank k₂ M)).image C.φ.symm.injective.injOn
  have hSmem : ∀ D' ∈ C.φ.symm '' projPoints M,
      D'.submodule ≤ ln (D (n + 1)) (D (n + 2)) ∧ (C.φ D').submodule ≤ M := by
    rintro _ ⟨ρ', hρ', rfl⟩
    have hρ'' : ρ'.submodule ≤ M := hρ'
    refine ⟨C.symm_le_of_le_T hbc.2 (hρ''.trans hMTs), by simpa using hρ''⟩
  have hln_cb : ln (D (n + 2)) (D (n + 1)) = ln (D (n + 1)) (D (n + 2)) := ln_comm _ _
  obtain ⟨F7, hF7, hmut⟩ := C.mutate hD (i := n + 1) (j := n + 2) (by omega) (by omega)
    (by omega) {Q} (by
      intro A hA
      rw [Finset.mem_singleton] at hA
      rw [hA]
      exact ⟨fun h => hQs (h.trans (ln_le_spn (by omega) (by omega))), D (n + 1),
        right_le_ln _ _, (hQg (n + 1) (by omega)).symm⟩)
  have hS'inf : ((C.φ.symm '' projPoints M) \ F7).Infinite := hSinf.diff hF7
  have hZex : ∀ D' ∈ (C.φ.symm '' projPoints M) \ F7,
      ∃ Z : ℙ k₂ V₂, Z.submodule = ln (C.φ D') R0 ⊓ ℓσ := by
    intro D' hD'
    obtain ⟨hD'm, hφD'M⟩ := hSmem D' hD'.1
    have hne' : C.φ D' ≠ R0 := fun e => hR0Ts (e ▸ (hφD'M.trans hMTs))
    have fin2' : finrank k₂ (ln (C.φ D') R0) = 2 := finrank_ln hne'
    have hle1 : ln (C.φ D') R0 ≤ ℓσ ⊔ R0.submodule := sup_le (hφD'M.trans hMP) le_sup_right
    have h1 := finrank_inf_ge (A := ln (C.φ D') R0) (B := ℓσ) (C := ℓσ ⊔ R0.submodule)
      (sup_le hle1 le_sup_left)
    have h2 := finrank_inf_le_one fin2' (fun h => hR0ℓσ ((right_le_ln _ _).trans h))
    exact exists_point_eq (by omega)
  haveI : Nonempty (ℙ k₂ V₂) := ⟨ρ⟩
  choose! Zf hZf using hZex
  have hZℓσ : ∀ D' ∈ (C.φ.symm '' projPoints M) \ F7, (Zf D').submodule ≤ ℓσ := by
    intro D' h; rw [hZf D' h]; exact inf_le_right
  have hZℓ' : ∀ D' ∈ (C.φ.symm '' projPoints M) \ F7,
      (Zf D').submodule ≤ ln (C.φ D') R0 := by
    intro D' h; rw [hZf D' h]; exact inf_le_left
  have hZR0 : ∀ D' ∈ (C.φ.symm '' projPoints M) \ F7, Zf D' ≠ R0 :=
    fun D' h e => hR0ℓσ (e ▸ hZℓσ D' h)
  have hφR0 : ∀ D' ∈ (C.φ.symm '' projPoints M) \ F7, C.φ D' ≠ R0 := fun D' h e =>
    hR0Ts (e ▸ ((hSmem D' h.1).2.trans hMTs))
  have hkey : ∀ D' ∈ (C.φ.symm '' projPoints M) \ F7,
      (C.φ D').submodule ≤ ln R0 (Zf D') := by
    intro D' h
    have h1 : (Zf D').submodule ≤ ln R0 (C.φ D') := by rw [ln_comm]; exact hZℓ' D' h
    have := ln_eq_of_le_ln (hφR0 D' h).symm h1 (hZR0 D' h)
    rw [this]; exact right_le_ln _ _
  have hinj : Set.InjOn (fun D' => C.φ.symm (Zf D')) ((C.φ.symm '' projPoints M) \ F7) := by
    intro D1 h1 D2 h2 heq
    have hZ : Zf D1 = Zf D2 := C.φ.symm.injective heq
    have hfin : finrank k₂ (ln R0 (Zf D1)) = 2 := finrank_ln (hZR0 D1 h1).symm
    have hN := finrank_inf_le_one hfin (fun h => hR0M ((left_le_ln _ _).trans h))
    by_contra hne12
    have hφne : C.φ D1 ≠ C.φ D2 := fun e => hne12 (C.φ.injective e)
    have := two_le_finrank_of_ne (M := ln R0 (Zf D1) ⊓ M) hφne
      (le_inf (hkey D1 h1) (hSmem D1 h1.1).2)
      (le_inf (hZ ▸ hkey D2 h2) (hSmem D2 h2.1).2)
    omega
  have hQm : finrank k₁ (ln (D (n + 2)) Q) = 2 := C.hL _ hcQ.2
  obtain ⟨EQ, hEQdef⟩ : ∃ EQ : Finset (ℙ k₁ V₁), EQ = (Finset.range (n + 1)).image D := ⟨_, rfl⟩
  have hEQ' : ∀ A ∈ EQ, ¬ A.submodule ≤ ln (D (n + 2)) Q ∧
      ∃ X0 : ℙ k₁ V₁, X0.submodule ≤ ln (D (n + 2)) Q ∧ GoodL C.L A X0 := by
    intro A hA
    rw [hEQdef] at hA
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hA
    have hh' := Finset.mem_range.1 hh
    refine ⟨?_, Q, right_le_ln _ _, hQg h (by omega)⟩
    intro hle
    have hne2 : D h ≠ D (n + 2) := (hD.good (show h ≤ n + 2 by omega) le_rfl (by omega)).1
    have heq := ln_eq_of_le_ln hcQ.1 hle hne2
    apply hQs
    calc Q.submodule ≤ ln (D (n + 2)) Q := right_le_ln _ _
      _ = ln (D (n + 2)) (D h) := heq.symm
      _ ≤ spn D (n + 2) := ln_le_spn le_rfl (by omega)
  have hfin8 := C.finite_bad hQm EQ hEQ'
  have hex : ∃ D' ∈ (C.φ.symm '' projPoints M) \ F7, C.φ.symm (Zf D') ∉
      ({D (n + 2)} ∪ {X | X.submodule ≤ ln (D (n + 2)) Q ∧ ∃ A ∈ EQ, ¬ GoodL C.L A X} :
        Set (ℙ k₁ V₁)) := by
    by_contra hcon
    push Not at hcon
    exact hS'inf (Set.Finite.of_injOn (fun D' hD' => hcon D' hD') hinj
      ((Set.finite_singleton _).union hfin8))
  obtain ⟨D', hD'S, hD'F⟩ := hex
  obtain ⟨Q'', hQ''def⟩ : ∃ Q'', Q'' = C.φ.symm (Zf D') := ⟨_, rfl⟩
  rw [← hQ''def] at hD'F
  have hφQ'' : C.φ Q'' = Zf D' := by rw [hQ''def]; simp
  have hQ''m : Q''.submodule ≤ ln (D (n + 2)) Q := by
    have h1 : (Zf D').submodule ≤ C.T (ln (D (n + 2)) Q) :=
      (hZℓσ D' hD'S).trans (sup_le (C.phi_le_T hcQ.2 (left_le_ln _ _))
        (C.phi_le_T hcQ.2 (right_le_ln _ _)))
    rw [hQ''def]; exact C.symm_le_of_le_T hcQ.2 h1
  have hQ''c : Q'' ≠ D (n + 2) := fun e => hD'F (Or.inl e)
  have hQ''g : ∀ h ≤ n, GoodL C.L (D h) Q'' := by
    intro h hh; by_contra hc
    exact hD'F (Or.inr ⟨hQ''m, D h,
      (by rw [hEQdef]; exact Finset.mem_image.2 ⟨h, Finset.mem_range.2 (by omega), rfl⟩), hc⟩)
  have hD'm : D'.submodule ≤ ln (D (n + 2)) (D (n + 1)) := by
    rw [hln_cb]; exact (hSmem D' hD'S.1).1
  obtain ⟨hD'c, hadm'', hspn'', hlnD', hgoodQ⟩ := hmut D' hD'm hD'S.2
  obtain ⟨D'', hD''⟩ : ∃ D'', D'' = Function.update D (n + 1) D' := ⟨_, rfl⟩
  rw [← hD''] at hadm'' hspn''
  have e0 : D'' n = D n := by rw [hD'']; exact Function.update_of_ne (by omega) _ _
  have e1 : D'' (n + 1) = D' := by rw [hD'']; exact Function.update_self ..
  have e2 : D'' (n + 2) = D (n + 2) := by rw [hD'']; exact Function.update_of_ne (by omega) _ _
  have hW0 : C.W D'' n = C.W D n := by rw [hD'']; exact C.W_update_lt D (Nat.lt_succ_self n) D'
  have hg'' := hadm''.good (show n ≤ n + 2 by omega) (show n + 1 ≤ n + 2 by omega) (by omega)
  rw [e0, e1] at hg''
  have hWD'' : C.W D'' (n + 1) = C.W D n ⊔ C.T (ln (D n) D') := by rw [W_succ, hW0, e0, e1]
  have hZW : (Zf D').submodule ≤ C.W D'' (n + 1) := by
    rw [hWD'']
    refine (hZℓ' D' hD'S).trans (sup_le ?_ ?_)
    · exact (C.phi_le_T hg''.2 (right_le_ln _ _)).trans le_sup_right
    · exact hR0W.trans le_sup_left
  -- Steps (8), (9)
  by_cases hQ''s : Q''.submodule ≤ spn D (n + 2)
  · apply hQs
    have heq : ln (D (n + 2)) Q'' = ln (D (n + 2)) Q := ln_eq_of_le_ln hcQ.1 hQ''m hQ''c
    calc Q.submodule ≤ ln (D (n + 2)) Q := right_le_ln _ _
      _ = ln (D (n + 2)) Q'' := heq.symm
      _ ≤ spn D (n + 2) := sup_le (le_spn le_rfl) hQ''s
  · have hQ''s' : ¬ Q''.submodule ≤ spn D'' (n + 2) := by rw [hspn'']; exact hQ''s
    obtain ⟨F9, hF9, hmut9⟩ := C.mutate hadm'' (i := n + 1) (j := n) (by omega) (by omega)
      (by omega) {D (n + 2), Q''} (by
        intro A hA
        have hA' : A = D (n + 2) ∨ A = Q'' := by simpa using hA
        rw [e0, e1]
        rcases hA' with h | h
        · rw [h]
          refine ⟨?_, D', right_le_ln _ _, ?_⟩
          · have := hadm''.not_le_ln (show n + 2 ≤ n + 2 by omega) (show n ≤ n + 2 by omega)
              (show n + 1 ≤ n + 2 by omega) (by omega) (by omega)
            rwa [e0, e1, e2] at this
          · have := hadm''.good (show n + 2 ≤ n + 2 by omega) (show n + 1 ≤ n + 2 by omega)
              (by omega)
            rwa [e2, e1] at this
        · rw [h]
          refine ⟨fun hle => hQ''s' (hle.trans ?_), D n, left_le_ln _ _, (hQ''g n le_rfl).symm⟩
          have := ln_le_spn (D := D'') (show n ≤ n + 2 by omega) (show n + 1 ≤ n + 2 by omega)
          rwa [e0, e1] at this)
    have hm9 : finrank k₁ (ln (D'' n) (D'' (n + 1))) = 2 := finrank_ln (hadm''.good
      (show n ≤ n + 2 by omega) (show n + 1 ≤ n + 2 by omega) (by omega)).1
    obtain ⟨X, hXm, hXF⟩ := ((infinite_projPoints (by omega :
      2 ≤ finrank k₁ (ln (D'' n) (D'' (n + 1))))).diff hF9).nonempty
    obtain ⟨hXj, hadm3, hspn3, hln3, hgood3⟩ := hmut9 X hXm hXF
    have hW3 : C.W (Function.update D'' (n + 1) X) (n + 1) = C.W D'' (n + 1) :=
      C.W_update_succ D'' n X hln3
    have hQ''X : GoodL C.L Q'' X := hgood3 Q'' (by simp)
    have hall3 : C.GoodAll (Function.update D'' (n + 1) X) (n + 1) Q'' := by
      intro i hi
      by_cases hin : i = n + 1
      · rw [hin, Function.update_self]; exact hQ''X.symm
      · have : i ≤ n := by omega
        rw [Function.update_of_ne hin, hD'', Function.update_of_ne hin]
        exact hQ''g i this
    have := hIH (n + 1) le_rfl (Function.update D'' (n + 1) X) Q'' hadm3.trunc hall3
      (by rw [hW3, hφQ'']; exact hZW)
    exact hQ''s (this.trans ((spn_mono (Nat.le_succ (n + 1))).trans
      (le_of_eq (hspn3.trans hspn''))))

end Cfg

end KLOS.Variant

end
