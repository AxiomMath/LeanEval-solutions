module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3FuseDeg

/-!
# ³D₄(3): `deg_witness'` — the degenerate-core data for `-1` and `u(1)`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedD4 CFSG.ClassicalInvolution.G2D4Models Matrix

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- **W1.** `S = -1`, `c₀ = M(-1,1,-1,-1)`, `d₀ = M(-1,-1,1,-1)`, `n = ω`. -/
theorem W1 (hq3 : Nat.card (fixedField σ) = 3) (hFr : ∀ c, σ c = c ^ 3) (hcard : Nat.card K = 27) :
    CoverDatum hσ (-1) := by
  haveI := charP_three (K := K) hcard
  obtain ⟨n, hn⟩ := omega_exists hσ hq3 hFr hcard
  have hn' : OmegaAct hσ n := hn
  refine datum_mk (neg_one_nonsq hcard) (two_ne' (K := K)) (hdet_c1 (K := K)) (hdet_d1 (K := K))
    (fpfM_c1 σ) (fpfM_d1 σ) (n := n) ?_ ?_
  · obtain ⟨C', hC'c, he⟩ := cM_mul_cM (hσ := hσ) (gSL (!![-1, 1; -1, -1] : Matrix (Fin 2) (Fin 2) K) (hdet_c1 (K := K)))
      (gSL (!![-1, -1; 1, -1] : Matrix (Fin 2) (Fin 2) K) (hdet_d1 (K := K)))
    rw [he]; congr 1
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, hC'c, coe_negone (K := K)]
    exact (mat_w1a (K := K)).symm
  · obtain ⟨A', hA'c, hA'⟩ := hn'.conj_cM (gSL (!![-1, 1; -1, -1] : Matrix (Fin 2) (Fin 2) K) (hdet_c1 (K := K)))
    rw [hA']; congr 1
    apply Subtype.ext
    rw [hA'c]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
    exact mat_w1b (K := K)

/-- `P = [[0,1],[-1,-1]]` -/
@[expose] def Psl : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨!![0, 1; -1, -1], by rw [det_fin_two_of]; ring⟩

/-- **W2.** `S = u(1)`, `c₀ = M(0,1,1,-1)`, `d₀ = M(1,-1,1,1)`, `n = ρ₁(P) ω`. -/
theorem W2 (hq3 : Nat.card (fixedField σ) = 3) (hFr : ∀ c, σ c = c ^ 3) (hcard : Nat.card K = 27) :
    CoverDatum hσ (uSL (1 : K)) := by
  haveI := charP_three (K := K) hcard
  obtain ⟨n, hn⟩ := omega_exists hσ hq3 hFr hcard
  have hn' : OmegaAct hσ n := hn
  refine datum_mk (neg_one_nonsq hcard) (two_ne' (K := K)) (hdet_c2 (K := K)) (hdet_d2 (K := K))
    (fpfM_c2 σ) (fpfM_d2 σ) (n := slShort σ hσ Psl * n) ?_ ?_
  · obtain ⟨C', hC'c, he⟩ := cM_mul_cM (hσ := hσ) (gSL (!![0, 1; 1, -1] : Matrix (Fin 2) (Fin 2) K) (hdet_c2 (K := K)))
      (gSL (!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) K) (hdet_d2 (K := K)))
    rw [he]; congr 1
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, hC'c, coe_uSL]
    exact (mat_w2a (K := K)).symm
  · obtain ⟨A', hA'c, hA'⟩ := hn'.conj_cM (gSL (!![0, 1; 1, -1] : Matrix (Fin 2) (Fin 2) K) (hdet_c2 (K := K)))
    obtain ⟨A'', hA''c, hA''⟩ := rho_conj_cM (σ := σ) (hσ := hσ) (Psl : Matrix.SpecialLinearGroup (Fin 2) K) A'
    have e : slShort σ hσ Psl * n * (cM hσ (gSL (!![0, 1; 1, -1] : Matrix (Fin 2) (Fin 2) K) (hdet_c2 (K := K))))⁻¹ *
        (slShort σ hσ Psl * n)⁻¹ = slShort σ hσ Psl * (n * (cM hσ (gSL (!![0, 1; 1, -1] : Matrix (Fin 2) (Fin 2) K)
          (hdet_c2 (K := K))))⁻¹ * n⁻¹) * (slShort σ hσ Psl)⁻¹ := by group
    rw [e, hA', hA'']; congr 1
    apply Subtype.ext
    rw [hA''c, hA'c]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
    exact mat_w2b (K := K)

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
