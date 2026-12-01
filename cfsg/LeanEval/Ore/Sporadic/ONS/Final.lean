module

public import LeanEval.Ore.Sporadic.ONS.Data
public import LeanEval.Ore.Sporadic.CertKitBig.Assembly
public import LeanEval.Ore.Sporadic.CertKitBig.Forced
public import LeanEval.Ore.Sporadic.CertKitBig.NonConj

/-!
# O'Nan × CertKitBig: centraliser bounds and non-conjugacy from kernel-checked searches

The labelling is trivial (`lab = 0`), no fixed-point profile (`FX = []`, `ord = 0`): the search is
the bare forced chain.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ONS

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.ON CFSG.Sporadic.ON.Native

/-- The search configuration with forced levels (`frc`: forcing table of the first class). -/
@[expose] def cfgF (frc : ℕ → Option (ℕ × ℕ)) (cg cg2 : List PA) : Cfg nPts 3 (List PA) where
  E := pathEnc onPath
  lab := fun _ _ => 0
  Ts := forcedTs onPath cg2 frc posT
  ord := 0
  cg := cg
  cg2 := cg2
  FX := []
  FXs := 0

theorem setupF (frc : ℕ → Option (ℕ × ℕ)) {cg cg2 : List PA} (hg : onPath.Valid cg)
    (hg2 : onPath.Valid cg2)
    (hfrc : ∀ i < 3, ∀ e j, frc i = some (e, j) → j < i ∧ app (onPath.perm cg ^ e) j = i) :
    Setup Gp (onPath.perm cg) (onPath.perm cg2) (cfgF frc cg cg2) where
  hmn := by unfold nPts; norm_num
  FX_spec := by intro fp hfp; simp [cfgF] at hfp
  cg_pr := ⟨hg, rfl⟩
  cg2_pr := ⟨hg2, rfl⟩
  lab_inv := fun σ _ p q _ _ => rfl
  Ts_mem := fun i hi x t ht => forcedTs_mem onPath cg2 frc posT hi x ht
  cover := forced_cover onPath (by unfold nPts; norm_num) ⟨hg, rfl⟩ ⟨hg2, rfl⟩ frc posT hfrc
    (fun i hi k hk => posT_eq hi hk) on_cover_raw
  base := on_base

theorem valid_perm_mem {cs : List PA} (hv : onPath.Valid cs) : onPath.perm cs ∈ Gp :=
  onPath.perm_mem cs hv

/-- **Centraliser bound** from the forced search. -/
theorem on_cent_le (frc : ℕ → Option (ℕ × ℕ)) {cs : List PA} (hv : onPath.Valid cs)
    (hfrc : ∀ i < 3, ∀ e j, frc i = some (e, j) → j < i ∧ app (onPath.perm cs ^ e) j = i)
    (A : ℕ → List ℕ)
    (hA : ∀ i < 3, ∀ t ∈ forcedTs onPath cs frc posT i [],
      onPath.ev t i ∈ A i ∨ (cfgF frc cs cs).condK i [] t = false ∨
      (cfgF frc cs cs).sub (3 - 1 - i) (i + 1) t = 0) :
    Nat.card (Subgroup.centralizer ({(⟨onPath.perm cs, valid_perm_mem hv⟩ : Gp)} : Set Gp))
      ≤ Nprod A 0 3 :=
  cent_card_le (valid_perm_mem hv) (setupF frc hv hv hfrc) A hA

/-- **Non-conjugacy** from the forced search. -/
theorem on_not_conj (frc : ℕ → Option (ℕ × ℕ)) {cj ck : List PA} (hj : onPath.Valid cj)
    (hk : onPath.Valid ck)
    (hfrc : ∀ i < 3, ∀ e j, frc i = some (e, j) → j < i ∧ app (onPath.perm cj ^ e) j = i)
    (h : (cfgF frc cj ck).sub 3 0 [] = 0) :
    ¬ IsConj (⟨onPath.perm cj, valid_perm_mem hj⟩ : Gp) ⟨onPath.perm ck, valid_perm_mem hk⟩ :=
  not_conj_of_sub (valid_perm_mem hj) (valid_perm_mem hk) (setupF frc hj hk hfrc) h

end CFSG.LeanEval.Ore.ONS
