module

public import LeanEval.Ore.Sporadic.ONS.Path

/-!
# O'Nan × CertKitBig: the `PathData` instance, cover/base facts, position table
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ONS

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.ON CFSG.Sporadic.ON.Native Matrix
  CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native
  CertificateChecks.KernelSpor.ONC CFSG.KS CFSG.KS.TBfs CFSG.KS.PEnum

/-- `τ_{i,k}` in the relabelled model -/
@[expose] noncomputable def tauP (i k : ℕ) : Perm (Fin nPts) := ρ (tauG i k)

theorem tauP_mem {i k : ℕ} : tauP i k ∈ Gp := ρ_mem_Gp _

@[expose] def tev (i k x : ℕ) : ℕ := pi (tevJF i k k (piInv x))

@[expose] def tinv (i k x : ℕ) : ℕ := pi (tinvJF i k k (piInv x))

theorem app_ρ (g : J) {p : ℕ} (hp : p < nPts) :
    CFSG.LeanEval.Ore.CertKitBig.app (ρ g) p = pi (idx nPts g (piInv p)) := by
  simp only [CFSG.LeanEval.Ore.CertKitBig.app, hp, dif_pos]
  exact ρ_val g p hp

theorem tev_eq {i : ℕ} (hi : i < 3) {k : ℕ} (hk : k < TCNT i) {p : ℕ} (hp : p < nPts) :
    tev i k p = CFSG.LeanEval.Ore.CertKitBig.app (tauP i k) p := by
  unfold tev tauP
  rw [app_ρ _ hp, tevJF_eq hi k k hk le_rfl _ (piInv_lt hp)]
  all_goals rfl

theorem tinv_eq {i : ℕ} (hi : i < 3) {k : ℕ} (hk : k < TCNT i) {p : ℕ} (hp : p < nPts) :
    tinv i k p = CFSG.LeanEval.Ore.CertKitBig.app (tauP i k)⁻¹ p := by
  unfold tinv tauP
  rw [← map_inv, app_ρ _ hp, tinvJF_eq hi k k hk le_rfl _ (piInv_lt hp)]
  all_goals rfl

/-- Path data for the O'Nan model (levels `i < 3`). -/
@[expose] noncomputable def onPath : PathData nPts 3 Gp where
  cnt := TCNT
  τ := tauP
  tev := tev
  tinv := tinv
  τ_mem := fun i hi k hk => tauP_mem
  tev_eq := fun i hi k hk p hp => tev_eq hi hk hp
  tinv_eq := fun i hi k hk p hp => tinv_eq hi hk hp

theorem pi_bpt {j : ℕ} (hj : j < 3) : pi (bpt j) = j := by
  unfold bpt pi; interval_cases j <;> simp

theorem piInv_idx {j : ℕ} (hj : j < 3) : piInv j = bpt j := by
  unfold bpt piInv; interval_cases j <;> simp

theorem on_cover_raw : ∀ i < 3, ∀ x ∈ Gp, (∀ j < i, CFSG.LeanEval.Ore.CertKitBig.app x j = j) →
    ∃ k < onPath.cnt i, (∀ j < i, CFSG.LeanEval.Ore.CertKitBig.app (onPath.τ i k) j = j) ∧
      CFSG.LeanEval.Ore.CertKitBig.app (onPath.τ i k) i = CFSG.LeanEval.Ore.CertKitBig.app x i := by
  intro i hi x hx hfix
  obtain ⟨g, rfl⟩ := (mem_Gp_iff x).1 hx
  have hfix' : ∀ j < i, idx nPts g (bpt j) = bpt j := by
    intro j hj
    have := hfix j hj
    rw [app_ρ g (show j < nPts by unfold nPts; omega), piInv_idx (by omega)] at this
    have h2 := congrArg piInv this
    rwa [piInv_pi, piInv_idx (by omega)] at h2
  obtain ⟨k, hk, hkp⟩ := orbit_mem g i hi hfix'
  have hk' : k < TCNT i := by rw [trees_size i hi] at hk; exact hk
  refine ⟨k, hk', fun j hj => ?_, ?_⟩
  · show CFSG.LeanEval.Ore.CertKitBig.app (ρ (tauG i k)) j = j
    rw [app_ρ _ (show j < nPts by unfold nPts; omega), piInv_idx (by omega)]
    erw [lvl_fix (i := i) (by omega) (tauG_mem hi hk') hj]
    exact pi_bpt (by omega)
  · show CFSG.LeanEval.Ore.CertKitBig.app (ρ (tauG i k)) i = _
    rw [app_ρ _ (show i < nPts by unfold nPts; omega), app_ρ _ (show i < nPts by unfold nPts; omega),
      piInv_idx hi]
    have e2 : r32 (TPTS i) k = idx nPts g (bpt i) := by rw [← ap_pts hi hk']; exact hkp
    exact congrArg pi ((tauG_base hi hk').trans e2)

theorem on_base : ∀ x ∈ Gp, (∀ j < 3, CFSG.LeanEval.Ore.CertKitBig.app x j = j) → x = 1 := by
  intro x hx h
  obtain ⟨g, rfl⟩ := (mem_Gp_iff x).1 hx
  have : g = 1 := by
    apply base_eq_one
    intro j hj
    have := h j hj
    rw [app_ρ g (show j < nPts by unfold nPts; omega), piInv_idx hj] at this
    have h2 := congrArg piInv this
    rwa [piInv_pi, piInv_idx hj] at h2
  rw [this, map_one]

/-- inverse of `k ↦ τ_{i,k}(i)` -/
@[expose] def posT (i q : ℕ) : ℕ := r32 (TPOS i) (piInv q)

theorem posT_eq {i : ℕ} (hi : i < 3) {k : ℕ} (hk : k < TCNT i) :
    posT i (tev i k i) = k := by
  rw [tev_eq hi hk (show i < nPts by unfold nPts; omega)]
  show posT i (CFSG.LeanEval.Ore.CertKitBig.app (ρ (tauG i k)) i) = k
  rw [app_ρ _ (show i < nPts by unfold nPts; omega), piInv_idx hi]
  have e1 : idx nPts (tauG i k) (bpt i) = r32 (TPTS i) k := tauG_base hi hk
  have e3 : posT i (pi (idx nPts (tauG i k) (bpt i))) = posT i (pi (r32 (TPTS i) k)) :=
    congrArg (fun z => posT i (pi z)) e1
  refine e3.trans ?_
  unfold posT
  rw [piInv_pi]
  exact ((tree_shape hi).2.2 k hk).2

end CFSG.LeanEval.Ore.ONS
