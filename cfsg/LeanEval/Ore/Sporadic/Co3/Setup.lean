module

public import LeanEval.Ore.Sporadic.Co3.TsCover
public import LeanEval.Ore.Sporadic.Co3.ChainLabels

/-! # Co₃: instantiating the generic search setup

Builds the search configuration `cfg` for `co3P` and proves the `Setup` hypotheses (labels, transversals, coverage, trivial base) from the Co₃-specific chain facts.
-/

public section

namespace CFSG.LeanEval.Ore.Co3S

open CFSG.Certificates CFSG.Sporadic.Schreier.Co3

/-- The search configuration for `co3P`: chain data are fixed, only the element differs. -/
@[expose] def cfg (GPP : List (ℕ × ℕ)) (FX : List (List ℕ × List ℕ)) (cg cg2 : ℕ) : Cfg where
  LT := LTf
  LP := LPf
  Ts := TsLit
  GPP := GPP
  FX := FX
  cg := cg
  cg2 := cg2

theorem setup_co3 (g g2 : P) (GPP : List (ℕ × ℕ)) (FX : List (List ℕ × List ℕ)) (cg cg2 : ℕ)
    (hGPP : ∀ pr ∈ GPP, ∃ e : ℕ, PR pr.1 (g ^ e) ∧ PR pr.2 (g2 ^ e))
    (hFX : ∀ fp ∈ FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 276) ∧
      (∀ y ∈ fp.2, y < 276) ∧ (∀ y < 276, (y ∈ fp.1 ↔ app (g ^ e) y = y)) ∧
      (∀ y < 276, (y ∈ fp.2 ↔ app (g2 ^ e) y = y)))
    (hcg : PR cg g) (hcg2 : PR cg2 g2) :
    Setup co3P g g2 (cfg GPP FX cg cg2) where
  GPP_spec := hGPP
  FX_spec := hFX
  cg_pr := hcg
  cg2_pr := hcg2
  tlab_inv := fun j h1 h7 σ hσ hfix p hp => tlab_inv_co3 j h1 h7 σ hσ hfix p hp
  plab_inv := fun j h1 h3 σ hσ hfix p q hp hq => plab_inv_co3 j h1 h3 σ hσ hfix p q hp hq
  Ts_mem := fun i hi pr hpr => by
    obtain ⟨τ, hτ, h1, h2, -⟩ := ts_elem hi pr hpr
    exact ⟨τ, hτ, h1, h2⟩
  cover := fun i hi x hx hfix => by
    have hlt : i < co3Chain.baseCount := by rw [baseCount_eq]; exact hi
    obtain ⟨pr, hpr, hdg⟩ := cover_img ⟨i, hlt⟩ x hx hfix
    obtain ⟨τ, hτ, h1, h2, hfx⟩ := ts_elem hi pr hpr
    refine ⟨τ, hτ, pr, hpr, h1, h2, hfx, ?_⟩
    have hi276 : i < 276 := by omega
    exact (dg_pr h1 hi276).symm.trans hdg
  base := base_trivial

end CFSG.LeanEval.Ore.Co3S
