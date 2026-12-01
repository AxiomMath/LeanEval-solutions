module

public import LeanEval.Ore.Sporadic.HNE.Orb

set_option maxRecDepth 100000

/-!
# `C(2B)`: `lab4` is a `Gp`-invariant labelling
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig

theorem pos0_prop {p : ℕ} (hp : p < 1920) :
    posF PosT 0 p < 1920 ∧ (treeD LTab ParT LabT).tev 0 (posF PosT 0 p) 0 = p := by
  have h := pos0_ok
  unfold chkPos0 at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.mem_range] at h
  exact h p hp

theorem lab4_inv_gp : ∀ σ ∈ Gp4, ∀ p q, p < 1920 → q < 1920 →
    lab4 LTab ParT LabT PosT R0T (app σ p) (app σ q) = lab4 LTab ParT LabT PosT R0T p q := by
  intro σ hσ p q hp hq
  have hσp : app σ p < 1920 := app_lt σ hp
  have hσq : app σ q < 1920 := app_lt σ hq
  obtain ⟨hk, hk0⟩ := pos0_prop hp
  obtain ⟨hk', hk0'⟩ := pos0_prop hσp
  set τ := (treeD LTab ParT LabT).tau Gp4 0 (posF PosT 0 p) with hτ
  set τ' := (treeD LTab ParT LabT).tau Gp4 0 (posF PosT 0 (app σ p)) with hτ'
  have hτG : τ ∈ Gp4 :=
    ((treeD LTab ParT LabT).tauF_mem treeFacts (by norm_num) _ _ hk le_rfl).1
  have hτ'G : τ' ∈ Gp4 :=
    ((treeD LTab ParT LabT).tauF_mem treeFacts (by norm_num) _ _ hk' le_rfl).1
  have e0 : app τ 0 = p := by rw [← tev_eq4 (by norm_num) hk (by norm_num), hk0]
  have e0' : app τ' 0 = app σ p := by
    rw [← tev_eq4 (by norm_num) hk' (by norm_num), hk0']
  have hs : τ'⁻¹ * σ * τ ∈ Gp4 := Gp4.mul_mem (Gp4.mul_mem (Gp4.inv_mem hτ'G) hσ) hτG
  have hs0 : app (τ'⁻¹ * σ * τ) 0 = 0 := by
    rw [app_mul, app_mul, e0, ← e0', app_inv_app]
  have hy : app τ⁻¹ q < 1920 := app_lt _ hq
  have key := R0_stab hs hs0 hy
  unfold lab4
  rw [tinv_eq4 (by norm_num) hk hq, tinv_eq4 (by norm_num) hk' hσq]
  rw [← key, app_mul, app_mul, app_app_inv]

end CFSG.LeanEval.Ore.HNE
