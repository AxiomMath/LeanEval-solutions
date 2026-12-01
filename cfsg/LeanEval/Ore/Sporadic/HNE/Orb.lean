module

public import LeanEval.Ore.Sporadic.HNE.LocalFinal
public import LeanEval.Ore.Sporadic.HNE.OrbChk

set_option maxRecDepth 100000

/-!
# `C(2B)`: the orbital label `lab4` is `Gp`-invariant
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig

theorem tev_eq4 {i k x : ℕ} (hi : i < 3) (hk : k < cntT i) (hx : x < 1920) :
    (treeD LTab ParT LabT).tev i k x = app ((treeD LTab ParT LabT).tau Gp4 i k) x :=
  ((treeD LTab ParT LabT).tauF_mem treeFacts hi k k hk le_rfl).2.1 x hx

theorem tinv_eq4 {i k x : ℕ} (hi : i < 3) (hk : k < cntT i) (hx : x < 1920) :
    (treeD LTab ParT LabT).tinv i k x = app ((treeD LTab ParT LabT).tau Gp4 i k)⁻¹ x :=
  ((treeD LTab ParT LabT).tauF_mem treeFacts hi k k hk le_rfl).2.2 x hx

theorem R0_letter {l : ℕ} (h1 : 4 ≤ l) (h2 : l < 12) {x : ℕ} (hx : x < 1920) :
    R0 R0T (Lt4 LTab l x) = R0 R0T x := by
  have h := r0_ok
  unfold chkR0 at h
  simp only [List.all_eq_true, beq_iff_eq, List.mem_range] at h
  have := h (l - 4) (by omega) x hx
  rwa [show 4 + (l - 4) = l by omega] at this

theorem labs_bound {i k : ℕ} (hi1 : 1 ≤ i) (hi3 : i < 3) (hk : k < cntT i) (hk0 : 0 < k) :
    4 ≤ dg 4 LabT (i * 1920 + k) ∧ dg 4 LabT (i * 1920 + k) < 12 := by
  have h := labs_ok
  unfold chkLabs at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at h
  have := h (i - 1) (by omega) k (by rw [show i - 1 + 1 = i by omega]; exact hk) hk0
  rwa [show i - 1 + 1 = i by omega] at this

theorem par_lt4 {i k : ℕ} (hi : i < 3) (hk : k < cntT i) (hk0 : 0 < k) :
    dg 11 ParT (i * 1920 + k) < k := by
  have h := shape_ok
  unfold chkShape at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at h
  exact (h i hi k hk hk0).1

theorem tevF_R0 {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i < 3) :
    ∀ (f k x : ℕ), k < cntT i → x < 1920 →
      (treeD LTab ParT LabT).tevF i f k x < 1920 ∧
        R0 R0T ((treeD LTab ParT LabT).tevF i f k x) = R0 R0T x := by
  intro f
  induction f with
  | zero => intro k x _ hx; exact ⟨hx, rfl⟩
  | succ f ih =>
    intro k x hk hx
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨hx, rfl⟩
    · have hk0' : 0 < k := Nat.pos_of_ne_zero hk0
      have hp := par_lt4 hi3 hk hk0'
      obtain ⟨hl1, hl2⟩ := labs_bound hi1 hi3 hk hk0'
      obtain ⟨h1, h2⟩ := ih (dg 11 ParT (i * 1920 + k)) x (by omega) hx
      have e : (treeD LTab ParT LabT).tevF i (f + 1) k x =
          Lt4 LTab (dg 4 LabT (i * 1920 + k))
            ((treeD LTab ParT LabT).tevF i f (dg 11 ParT (i * 1920 + k)) x) := by
        simp only [TreeData.tevF, hk0, if_false]
        rfl
      rw [e]
      exact ⟨let_lt _ hl2 _ h1, by rw [R0_letter hl1 hl2 h1, h2]⟩

theorem R0_tau {i k : ℕ} (hi1 : 1 ≤ i) (hi3 : i < 3) (hk : k < cntT i) {x : ℕ} (hx : x < 1920) :
    R0 R0T (app ((treeD LTab ParT LabT).tau Gp4 i k) x) = R0 R0T x := by
  rw [← tev_eq4 hi3 hk hx]
  exact (tevF_R0 hi1 hi3 k k x hk hx).2

theorem R0_stab {s : P 1920} (hs : s ∈ Gp4) (h0 : app s 0 = 0) {x : ℕ} (hx : x < 1920) :
    R0 R0T (app s x) = R0 R0T x := by
  obtain ⟨hcov, hbase, -⟩ := chain4
  have hcnt : ∀ i, (treeD LTab ParT LabT).cnt i = cntT i := fun i => rfl
  -- level 1
  obtain ⟨k1, hk1, hf1, hi1⟩ := hcov 1 (by norm_num) s hs (fun j hj => by
    have : j = 0 := by omega
    subst this; exact h0)
  set τ1 := (treeD LTab ParT LabT).tau Gp4 1 k1 with hτ1
  have hτ1G : τ1 ∈ Gp4 := ((treeD LTab ParT LabT).tauF_mem treeFacts (by norm_num) k1 k1 hk1 le_rfl).1
  set s1 := τ1⁻¹ * s with hs1
  have hs1G : s1 ∈ Gp4 := Gp4.mul_mem (Gp4.inv_mem hτ1G) hs
  have hs1f : ∀ j < 2, app s1 j = j := by
    intro j hj
    rw [hs1, app_mul]
    rcases Nat.lt_or_ge j 1 with h | h
    · have : j = 0 := by omega
      subst this
      rw [h0]
      have := hf1 0 (by norm_num)
      have e := congrArg (app τ1⁻¹) this
      rw [app_inv_app] at e
      exact e.symm
    · have : j = 1 := by omega
      subst this
      rw [← hi1, app_inv_app]
  -- level 2
  obtain ⟨k2, hk2, hf2, hi2⟩ := hcov 2 (by norm_num) s1 hs1G (fun j hj => hs1f j hj)
  set τ2 := (treeD LTab ParT LabT).tau Gp4 2 k2 with hτ2
  have hτ2G : τ2 ∈ Gp4 := ((treeD LTab ParT LabT).tauF_mem treeFacts (by norm_num) k2 k2 hk2 le_rfl).1
  have hs2G : τ2⁻¹ * s1 ∈ Gp4 := Gp4.mul_mem (Gp4.inv_mem hτ2G) hs1G
  have hs2 : τ2⁻¹ * s1 = 1 := by
    apply hbase _ hs2G
    intro j hj
    rw [app_mul]
    rcases Nat.lt_or_ge j 2 with h | h
    · rw [hs1f j h]
      have := hf2 j h
      have e := congrArg (app τ2⁻¹) this
      rw [app_inv_app] at e
      exact e.symm
    · have : j = 2 := by omega
      subst this
      rw [← hi2, app_inv_app]
  have hs1eq : s1 = τ2 := by
    have := congrArg (fun y => τ2 * y) hs2
    simpa using this
  have hseq : s = τ1 * τ2 := by
    rw [← hs1eq, hs1]; group
  rw [hseq, app_mul]
  have hy : app τ2 x < 1920 := by
    rw [← tev_eq4 (by norm_num) hk2 hx]
    exact (tevF_R0 (i := 2) (by norm_num) (by norm_num) k2 k2 x hk2 hx).1
  rw [R0_tau (by norm_num) (by norm_num) hk1 hy, R0_tau (by norm_num) (by norm_num) hk2 hx]

end CFSG.LeanEval.Ore.HNE
