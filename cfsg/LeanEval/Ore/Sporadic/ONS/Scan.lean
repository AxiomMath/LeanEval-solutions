module

public import LeanEval.Ore.Sporadic.ONS.Final

/-!
# O'Nan: the level-0 scan of the forced search, split into independently checkable ranges
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ONS

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.ON CFSG.Sporadic.ON.Native

/-- per-candidate check at level 0: the forced subtree is dead, or the image is in `A0` -/
@[expose] def scanB (frc : ℕ → Option (ℕ × ℕ)) (cs : List PA) (A0 : List ℕ) (k : ℕ) : Bool :=
  decide ((cfgF frc cs cs).sub 2 1 [(false, 0, k)] = 0) || A0.contains (onPath.ev [(false, 0, k)] 0)

@[expose] def scanRange (frc : ℕ → Option (ℕ × ℕ)) (cs : List PA) (A0 : List ℕ) (lo len : ℕ) : Bool :=
  (List.range' lo len).all (scanB frc cs A0)

theorem scanRange_spec {frc cs A0 lo len} (h : scanRange frc cs A0 lo len = true) :
    ∀ k, lo ≤ k → k < lo + len → scanB frc cs A0 k = true := by
  intro k h1 h2
  unfold scanRange at h
  rw [List.all_eq_true] at h
  exact h k (List.mem_range'.2 ⟨k - lo, by omega, by omega⟩)

theorem range_append {P : ℕ → Prop} {a b c : ℕ} (h1 : ∀ i, a ≤ i → i < b → P i)
    (h2 : ∀ i, b ≤ i → i < c → P i) : ∀ i, a ≤ i → i < c → P i := by
  intro i ha hc
  by_cases h : i < b
  · exact h1 i ha h
  · exact h2 i (by omega) hc

theorem scanB_spec {frc cs A0 k} (h : scanB frc cs A0 k = true) :
    onPath.ev [(false, 0, k)] 0 ∈ A0 ∨ (cfgF frc cs cs).condK 0 [] [(false, 0, k)] = false ∨
      (cfgF frc cs cs).sub (3 - 1 - 0) (0 + 1) [(false, 0, k)] = 0 := by
  unfold scanB at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

/-- from the scan to the hypothesis `hA` of `on_cent_le` for the forced search -/
theorem hA_of_scan (frc : ℕ → Option (ℕ × ℕ)) (cs : List PA) (A : ℕ → List ℕ)
    (hnone : frc 0 = none)
    (hscan : ∀ k, k < CertificateChecks.KernelSpor.ONC.TCNT 0 → scanB frc cs (A 0) k = true)
    (h1 : ∀ t ∈ forcedTs onPath cs frc posT 1 [],
      onPath.ev t 1 ∈ A 1 ∨ (cfgF frc cs cs).condK 1 [] t = false ∨
        (cfgF frc cs cs).sub (3 - 1 - 1) (1 + 1) t = 0)
    (h2 : ∀ t ∈ forcedTs onPath cs frc posT 2 [],
      onPath.ev t 2 ∈ A 2 ∨ (cfgF frc cs cs).condK 2 [] t = false ∨
        (cfgF frc cs cs).sub (3 - 1 - 2) (2 + 1) t = 0) :
    ∀ i < 3, ∀ t ∈ forcedTs onPath cs frc posT i [],
      onPath.ev t i ∈ A i ∨ (cfgF frc cs cs).condK i [] t = false ∨
      (cfgF frc cs cs).sub (3 - 1 - i) (i + 1) t = 0 := by
  intro i hi t ht
  interval_cases i
  · unfold forcedTs at ht
    rw [hnone] at ht
    simp only [Option.elim] at ht
    unfold pathTs at ht
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
    exact scanB_spec (hscan k (by simpa [onPath] using List.mem_range.1 hk))
  · exact h1 t ht
  · exact h2 t ht


@[expose] def validB (cs : List PA) : Bool :=
  cs.all fun a => decide (a.2.1 < 3 ∧ a.2.2 < CertificateChecks.KernelSpor.ONC.TCNT a.2.1)

theorem valid_of_validB {cs : List PA} (h : validB cs = true) : onPath.Valid cs := by
  intro a ha
  unfold validB at h
  rw [List.all_eq_true] at h
  have := h a ha
  simpa [onPath] using this


/-- forcing table: level 1 forced by `g^e1 0 = 1`, level 2 by `g^e2 0 = 2` -/
@[expose] def frcE (e1 e2 : ℕ) : ℕ → Option (ℕ × ℕ) := fun i =>
  if i = 1 then some (e1, 0) else if i = 2 then some (e2, 0) else none

theorem hfrc_frcE {cs : List PA} (hv : onPath.Valid cs) {e1 e2 : ℕ}
    (h1 : (fun w => onPath.ev cs w)^[e1] 0 = 1) (h2 : (fun w => onPath.ev cs w)^[e2] 0 = 2) :
    ∀ i < 3, ∀ e j, frcE e1 e2 i = some (e, j) → j < i ∧ app (onPath.perm cs ^ e) j = i := by
  intro i hi e j h
  have key : ∀ e, app (onPath.perm cs ^ e) 0 = (fun w => onPath.ev cs w)^[e] 0 := fun e =>
    (iter_ev (D := onPath) (cg2 := cs) (g2 := onPath.perm cs) ⟨hv, rfl⟩ e 0
      (by unfold nPts; omega)).symm
  unfold frcE at h
  split_ifs at h with c1 c2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    subst c1
    exact ⟨by omega, by rw [key, h1]⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    subst c2
    exact ⟨by omega, by rw [key, h2]⟩

/-- **Centraliser bound from the scan.** -/
theorem on_cent_le_scan (cs : List PA) (A0 : List ℕ) (e1 e2 : ℕ) (hv : validB cs = true)
    (hi1 : (fun w => onPath.ev cs w)^[e1] 0 = 1) (hi2 : (fun w => onPath.ev cs w)^[e2] 0 = 2)
    (hscan : ∀ k, k < CertificateChecks.KernelSpor.ONC.TCNT 0 → scanB (frcE e1 e2) cs A0 k = true)
    (h1 : ∀ t ∈ forcedTs onPath cs (frcE e1 e2) posT 1 [],
      onPath.ev t 1 ∈ [1] ∨ (cfgF (frcE e1 e2) cs cs).condK 1 [] t = false ∨
        (cfgF (frcE e1 e2) cs cs).sub (3 - 1 - 1) (1 + 1) t = 0)
    (h2 : ∀ t ∈ forcedTs onPath cs (frcE e1 e2) posT 2 [],
      onPath.ev t 2 ∈ [2] ∨ (cfgF (frcE e1 e2) cs cs).condK 2 [] t = false ∨
        (cfgF (frcE e1 e2) cs cs).sub (3 - 1 - 2) (2 + 1) t = 0) :
    Nat.card (Subgroup.centralizer ({(⟨onPath.perm cs, valid_perm_mem (valid_of_validB hv)⟩ : Gp)}
      : Set Gp)) ≤ A0.length := by
  have hv' := valid_of_validB hv
  have := on_cent_le (frcE e1 e2) hv' (hfrc_frcE hv' hi1 hi2)
    (fun i => if i = 0 then A0 else if i = 1 then [1] else [2])
    (hA_of_scan (frcE e1 e2) cs (fun i => if i = 0 then A0 else if i = 1 then [1] else [2])
      (by simp [frcE]) (by simpa using hscan) (by simpa using h1) (by simpa using h2))
  simpa [Nprod] using this

theorem TCNT0 : CertificateChecks.KernelSpor.ONC.TCNT 0 = 245520 :=
  CertificateChecks.KernelSpor.ONC.tcnt_chain.1

/-- non-conjugacy scan: the forced subtree below the level-0 candidate `k` is dead -/
@[expose] def scanN (frc : ℕ → Option (ℕ × ℕ)) (cj ck : List PA) (k : ℕ) : Bool :=
  decide ((cfgF frc cj ck).sub 2 1 [(false, 0, k)] = 0)

@[expose] def scanNRange (frc : ℕ → Option (ℕ × ℕ)) (cj ck : List PA) (lo len : ℕ) : Bool :=
  (List.range' lo len).all (scanN frc cj ck)

theorem scanNRange_spec {frc cj ck lo len} (h : scanNRange frc cj ck lo len = true) :
    ∀ k, lo ≤ k → k < lo + len → scanN frc cj ck k = true := by
  intro k h1 h2
  unfold scanNRange at h
  rw [List.all_eq_true] at h
  exact h k (List.mem_range'.2 ⟨k - lo, by omega, by omega⟩)

theorem sub3_zero_of_scan (frc : ℕ → Option (ℕ × ℕ)) (cj ck : List PA) (hnone : frc 0 = none)
    (hscan : ∀ k, k < CertificateChecks.KernelSpor.ONC.TCNT 0 → scanN frc cj ck k = true) :
    (cfgF frc cj ck).sub 3 0 [] = 0 := by
  show ((forcedTs onPath ck frc posT 0 []).map fun t =>
    if (cfgF frc cj ck).condK 0 [] t then (cfgF frc cj ck).sub 2 1 ([] ++ t) else 0).sum = 0
  unfold forcedTs
  rw [hnone]
  simp only [Option.elim]
  unfold pathTs
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
  have hk' : k < CertificateChecks.KernelSpor.ONC.TCNT 0 := by simpa [onPath] using List.mem_range.1 hk
  have := hscan k hk'
  unfold scanN at this
  simp only [decide_eq_true_eq] at this
  simp [this]

end CFSG.LeanEval.Ore.ONS
