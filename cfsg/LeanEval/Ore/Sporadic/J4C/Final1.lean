module

public import LeanEval.Ore.Sporadic.J4C.TabChain
public import LeanEval.Ore.Sporadic.J4C.Lab
public import LeanEval.Ore.Sporadic.CertKitBig.Assembly
public import LeanEval.Ore.Sporadic.CertKitBig.NonConj

/-!
# J4-3A: the CertKitBig search configuration on the 1980 points
Function codes `ℕ → ℕ`: the code of a permutation is the function itself; the level-`i` candidates are the
node functions (fast on the base points `< 3`, the tree path otherwise).
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open Equiv CFSG.LeanEval.Ore.CertKitBig

@[expose] def encF : Enc 1980 (Nat → Nat) where
  dg f k := f k
  mc f g := fun k => f (g k)
  idC := fun k => k
  PR f σ := ∀ k < 1980, f k = app σ k
  dg_pr := fun h _ hk => h _ hk
  mc_pr := fun {x y σ τ} hx hy k hk => by
    show x (y k) = app (σ * τ) k
    rw [app_mul, ← hy k hk, ← hx (y k) (by rw [hy k hk]; exact app_lt _ hk)]
  idC_pr := fun k _ => by rw [app_one]
  pr_unique := fun hx hy => eq_of_app (fun k hk => (hx k hk).symm.trans (hy k hk))

theorem baseN_eq {i k j : Nat} (hi : i < 3) (hk : k < cntN i) (hj : j < 3) :
    baseN i k j = tdat.tev i k j := by
  have h := base_ok
  rw [baseOK, List.all_eq_true] at h
  have h1 := h i (List.mem_range.2 hi)
  rw [List.all_eq_true] at h1
  have h2 := h1 k (List.mem_range.2 hk)
  rw [List.all_eq_true] at h2
  simpa using h2 j (List.mem_range.2 hj)

@[expose] def nodeF (i k : Nat) : Nat → Nat := fun p => if p < 3 then baseN i k p else tdat.tev i k p

theorem nodeF_pr {i k : Nat} (hi : i < 3) (hk : k < cntN i) :
    encF.PR (nodeF i k) (tauJ i k) := by
  intro p hp
  obtain ⟨_, h2, _⟩ := tau_facts hi hk
  unfold nodeF
  split_ifs with h
  · rw [baseN_eq hi hk h]; exact h2 p hp
  · exact h2 p hp

@[expose] def cfgOf (ord cg cg2 : Nat) : Cfg 1980 3 (Nat → Nat) where
  E := encF
  lab := labM
  Ts := fun i _ => (List.range (cntN i)).map (nodeF i)
  ord := ord
  cg := fun k => ap11 cg k
  cg2 := fun k => ap11 cg2 k
  FX := []
  FXs := 0

theorem setup_of
    (hlab : ∀ σ ∈ Gp, ∀ p q : Nat, p < 1980 → q < 1980 → labM (app σ p) (app σ q) = labM p q)
    {σ σ' : Perm (Fin 1980)} (hσ : σ ∈ Gp) (hσ' : σ' ∈ Gp) {ord cg cg2 : Nat}
    (h1 : ∀ k < 1980, ap11 cg k = app σ k) (h2 : ∀ k < 1980, ap11 cg2 k = app σ' k) :
    Setup Gp σ σ' (cfgOf ord cg cg2) where
  hmn := by norm_num
  FX_spec := fun fp hfp => absurd hfp (by simp [cfgOf])
  cg_pr := h1
  cg2_pr := h2
  lab_inv := hlab
  Ts_mem := fun i hi _ t ht => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
    have hk' : k < cntN i := List.mem_range.1 hk
    exact ⟨_, (tau_facts hi hk').1, nodeF_pr hi hk'⟩
  cover := fun i hi x hx xc hxc y hy hyc hag => by
    have hxy : x⁻¹ * y ∈ Gp := Gp.mul_mem (Gp.inv_mem hx) hy
    obtain ⟨k, hk, hfix, hik⟩ := chainJ.1 i hi (x⁻¹ * y) hxy (fun j hj => by
      rw [app_mul, hag j hj, app_inv_app])
    have hk' : k < cntN i := hk
    exact ⟨tauJ i k, (tau_facts hi hk').1, nodeF i k,
      List.mem_map.2 ⟨k, List.mem_range.2 hk', rfl⟩, nodeF_pr hi hk', hfix, hik⟩
  base := chainJ.2

end CFSG.LeanEval.Ore.J4C
