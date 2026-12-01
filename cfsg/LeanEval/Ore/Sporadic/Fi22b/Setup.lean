module

public import LeanEval.Ore.Sporadic.Fi22b.AdjInv
public import LeanEval.Ore.Sporadic.Fi22b.AdjFastEq

/-!
# `Fi22`: instantiating the search configuration

Builds the concrete search configuration `cfg` (chain, labels, adjacency, transversals, base
points) for the permutation model of `Fi22` and proves the `Setup` structure `setup_fi22` needed
by the generic commutator-search certificate checker `CFSG.KS`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Certificates CFSG.Monster.B.Fischer CFSG.KS CFSG.KS.Raw CFSG.KC.Enum
  CertificateChecks.KernelSpor

/-- The search configuration for `fi22P`: chain data are fixed, only the element differs. -/
@[expose] noncomputable def cfg (GPP : List (ℕ × ℕ)) (FX : List (List ℕ × List ℕ)) (cg cg2 : ℕ) :
    Cfg where
  LT := LTf
  ADJ := ADJf
  LR := Fi22PC.LR
  TR := Fi22PC.TR
  TRI := Fi22PC.TRI
  BP := Fi22PC.BP
  GPP := GPP
  FX := FX
  cg := cg
  cg2 := cg2
  CM := fun _ => ALLM

theorem cfg_bpt (GPP FX cg cg2) (j : ℕ) (hj : j < 6) : (cfg GPP FX cg cg2).bpt j = bpL j :=
  bpt_eq j hj

/-- The search configuration `cfg` is a valid `Setup` for `fi22P`, given the certified
data `GPP`, `FX`, `cg`, `cg2` for a pair of elements `g`, `g2`. -/
theorem setup_fi22 (g g2 : P) (GPP : List (ℕ × ℕ)) (FX : List (List ℕ × List ℕ)) (cg cg2 : ℕ)
    (hGPP : ∀ pr ∈ GPP, ∃ e : ℕ, PR pr.1 (g ^ e) ∧ PR pr.2 (g2 ^ e))
    (hFX : ∀ fp ∈ FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 3510) ∧
      (∀ y ∈ fp.2, y < 3510) ∧ (∀ y < 3510, (y ∈ fp.1 ↔ app (g ^ e) y = y)) ∧
      (∀ y < 3510, (y ∈ fp.2 ↔ app (g2 ^ e) y = y)))
    (hcg : PR cg g) (hcg2 : PR cg2 g2) :
    Setup fi22P g g2 (cfg GPP FX cg cg2) where
  bp_lt := fun j hj => by rw [cfg_bpt _ _ _ _ j hj]; exact bpL_lt j hj
  GPP_spec := hGPP
  FX_spec := hFX
  cg_pr := hcg
  cg2_pr := hcg2
  adj_inv := fun s hs p q hp hq => by
    have h1 : ∀ a b : ℕ, a < 3510 → adjb ADJf a b = adjb ADJrow a b := fun a b ha => by
      simp only [adjb, ADJf_eq a ha]
    change adjb ADJf (app s p) (app s q) = adjb ADJf p q
    rw [h1 _ _ (app_lt s hp), h1 _ _ hp]
    exact adj_inv_fi22 s hs p q hp hq
  tlab_inv := fun j h1 h6 σ hσ hfix p hp =>
    tlab_inv_fi22 j h1 h6 σ hσ (fun m hm => by
      have := hfix m hm
      rwa [cfg_bpt _ _ _ _ m (by omega)] at this) p hp
  tree := fun i hi k hk => by
    obtain ⟨τ, hτ, h1, h2, h3, h4⟩ := tree_fact i hi k hk
    refine ⟨τ, hτ, h1, h2, fun j hj => ?_, ?_⟩
    · rw [cfg_bpt _ _ _ _ j (by omega)]; exact h3 j hj
    · rw [cfg_bpt _ _ _ _ i hi]; exact h4
  cover := fun i hi x hx hfix => by
    obtain ⟨k, hk, hkimg⟩ := cover_fact i hi x hx (fun j hj => by
      have := hfix j hj
      rwa [cfg_bpt _ _ _ _ j (by omega)] at this)
    exact ⟨k, hk, by rw [cfg_bpt _ _ _ _ i hi]; exact hkimg⟩
  pos_inv := fun i hi k hk => pos_fact i hi k hk
  cm_lt := fun i _ v hv => ALLM_hi v hv
  cm_spec := fun y _ _ i hi => by
    rw [cfg_bpt _ _ _ _ i hi]; exact ALLM_bit _ (app_lt y (bpL_lt i hi))
  base := fun x hx hfix => base_trivial x hx (fun j hj => by
    have := hfix j hj
    rwa [cfg_bpt _ _ _ _ j hj] at this)

end CFSG.LeanEval.Ore.Fi22S
