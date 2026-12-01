module

public import LeanEval.Ore.Sporadic.D3D42.Glue2
public import Mathlib.Tactic.IntervalCases

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

open Equiv

/-- a letter `±(h+1)` of a word. -/
@[expose] def wl {M : Type*} [Group M] (g : ℕ → M) (z : Int) : M :=
  if 0 < z then g (z.toNat - 1) else (g ((-z).toNat - 1))⁻¹

/-- evaluate a word in generators `g`. -/
@[expose] def wperm {M : Type*} [Group M] (g : ℕ → M) : List Int → M
  | [] => 1
  | z :: w => wl g z * wperm g w

/-- a letter on codes. -/
@[expose] def wlc (S SI : ℕ → ℕ) (z : Int) : ℕ :=
  if 0 < z then S (z.toNat - 1) else SI ((-z).toNat - 1)

/-- the same word on codes. -/
@[expose] noncomputable def wcode (S SI : ℕ → ℕ) : List Int → ℕ
  | [] => data.E.idC
  | z :: w => data.E.mc (wlc S SI z) (wcode S SI w)

theorem PR_word {k : ℕ} (S SI : ℕ → ℕ) (g : ℕ → Perm (Fin 819))
    (hS : ∀ h < k, data.E.PR (S h) (g h)) (hSI : ∀ h < k, data.E.PR (SI h) (g h)⁻¹) :
    ∀ w : List Int, (∀ z ∈ w, 0 < z.natAbs ∧ z.natAbs ≤ k) →
      data.E.PR (wcode S SI w) (wperm g w)
  | [], _ => data.E.idC_pr
  | z :: w, hw => by
    have hz := hw z (List.mem_cons_self ..)
    have hrest := PR_word S SI g hS hSI w (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    refine data.E.mc_pr ?_ hrest
    by_cases h0 : 0 < z
    · have e1 : wlc S SI z = S (z.toNat - 1) := if_pos h0
      have e2 : wl g z = g (z.toNat - 1) := if_pos h0
      rw [e1]; show data.E.PR _ (wl (M := Perm (Fin 819)) g z); rw [e2]; exact hS _ (by omega)
    · have e1 : wlc S SI z = SI ((-z).toNat - 1) := if_neg h0
      have e2 : wl g z = (g ((-z).toNat - 1))⁻¹ := if_neg h0
      rw [e1]; show data.E.PR _ (wl (M := Perm (Fin 819)) g z); rw [e2]; exact hSI _ (by omega)

theorem wperm_mem {M : Type*} [Group M] (g : ℕ → M) (H : Subgroup M) {k : ℕ}
    (hg : ∀ h < k, g h ∈ H) : ∀ w : List Int, (∀ z ∈ w, 0 < z.natAbs ∧ z.natAbs ≤ k) →
      wperm g w ∈ H
  | [], _ => H.one_mem
  | z :: w, hw => by
    have hz := hw z (List.mem_cons_self ..)
    have hrest := wperm_mem g H hg w (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    refine H.mul_mem ?_ hrest
    by_cases h0 : 0 < z
    · have e2 : wl g z = g (z.toNat - 1) := if_pos h0
      rw [e2]; exact hg _ (by omega)
    · have e2 : wl g z = (g ((-z).toNat - 1))⁻¹ := if_neg h0
      rw [e2]; exact H.inv_mem (hg _ (by omega))

/-- the generators indexed by `ℕ`. -/
noncomputable def genN (h : ℕ) : Perm (Fin 819) := if hh : h < 8 then gen8 ⟨h, hh⟩ else 1

/-- `A`, `B` as an indexed family. -/
noncomputable def genAB (h : ℕ) : Perm (Fin 819) := if h = 0 then permA else permB

@[expose] noncomputable def codeAB (h : ℕ) : ℕ := if h = 0 then data.CA else data.CB
@[expose] noncomputable def codeABi (h : ℕ) : ℕ := if h = 0 then data.CAi else data.CBi

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem w8AB : ∀ i < 8, wcode codeAB codeABi (G8inAB.getD i []) = G8code.getD i 0 := by
  decide +kernel
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wA8 : wcode (fun h => G8code.getD h 0) (fun h => G8inv.getD h 0) AinG8 = data.CA := by
  decide +kernel
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem wB8 : wcode (fun h => G8code.getD h 0) (fun h => G8inv.getD h 0) BinG8 = data.CB := by
  decide +kernel
theorem lettersAB : ∀ i < 8, ∀ z ∈ G8inAB.getD i [], 0 < z.natAbs ∧ z.natAbs ≤ 2 := by decide +kernel
theorem lettersA : ∀ z ∈ AinG8, 0 < z.natAbs ∧ z.natAbs ≤ 8 := by decide +kernel
theorem lettersB : ∀ z ∈ BinG8, 0 < z.natAbs ∧ z.natAbs ≤ 8 := by decide +kernel

theorem gen8_eq_word (i : Fin 8) : gen8 i = wperm genAB (G8inAB.getD i []) := by
  have h1 : data.E.PR (wcode codeAB codeABi (G8inAB.getD i [])) (wperm genAB (G8inAB.getD i [])) := by
    refine PR_word (k := 2) codeAB codeABi genAB (fun h hh => ?_) (fun h hh => ?_) _
      (lettersAB i i.2)
    · interval_cases h
      · simpa [codeAB, genAB] using hA
      · simpa [codeAB, genAB] using hB
    · interval_cases h
      · simpa [codeABi, genAB] using hAi
      · simpa [codeABi, genAB] using hBi
  rw [w8AB i i.2] at h1
  exact data.E.pr_unique (h8 i) h1

theorem permA_eq_word : permA = wperm genN AinG8 := by
  have h1 : data.E.PR (wcode (fun h => G8code.getD h 0) (fun h => G8inv.getD h 0) AinG8)
      (wperm genN AinG8) := by
    refine PR_word (k := 8) _ _ genN (fun h hh => ?_) (fun h hh => ?_) _ lettersA
    · simpa [genN, hh] using h8 ⟨h, hh⟩
    · simpa [genN, hh] using h8i ⟨h, hh⟩
  rw [wA8] at h1
  exact data.E.pr_unique hA h1

theorem permB_eq_word : permB = wperm genN BinG8 := by
  have h1 : data.E.PR (wcode (fun h => G8code.getD h 0) (fun h => G8inv.getD h 0) BinG8)
      (wperm genN BinG8) := by
    refine PR_word (k := 8) _ _ genN (fun h hh => ?_) (fun h hh => ?_) _ lettersB
    · simpa [genN, hh] using h8 ⟨h, hh⟩
    · simpa [genN, hh] using h8i ⟨h, hh⟩
  rw [wB8] at h1
  exact data.E.pr_unique hB h1

/-- The subgroup generated by the eight generators. -/
noncomputable def Hgp : Subgroup (Perm (Fin 819)) := Subgroup.closure (Set.range gen8)

theorem Hgp_eq : Hgp = Subgroup.closure {permA, permB} := by
  apply le_antisymm
  · rw [Hgp, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    rw [gen8_eq_word]
    refine wperm_mem genAB _ (k := 2) (fun h hh => ?_) _ (lettersAB i i.2)
    interval_cases h
    · exact Subgroup.subset_closure (by simp [genAB])
    · exact Subgroup.subset_closure (by simp [genAB])
  · rw [Subgroup.closure_le]
    have hg : ∀ h < 8, genN h ∈ Hgp := fun h hh => by
      simp only [genN, hh, dif_pos]
      exact Subgroup.subset_closure ⟨_, rfl⟩
    rintro x (rfl | rfl)
    · rw [permA_eq_word]; exact wperm_mem genN Hgp hg _ lettersA
    · rw [permB_eq_word]; exact wperm_mem genN Hgp hg _ lettersB

end CFSG.LeanEval.Ore.CertKit.D3D42
