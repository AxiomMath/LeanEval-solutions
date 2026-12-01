module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadPhysicalPacketCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BroadPhysicalPacketSum
open Complex Real PhysicalProfileDyadic

/-- Summing physical dilation losses costs a fixed polynomial in the actual broad
cutoffs, independently of the arbitrary dyadic partition truncation. -/
theorem sum_le {N : Fin 4 → ℕ} {K : ℕ} (s : Finset (Index 4))
    (hs : s⊆BroadPhysicalPacketCount.relevant N K) (σ : Fin 4 → ℝ)
    (hσ0 : ∀i,0≤σ i) (hσ2 : ∀i,σ i≤2) (f : Index 4 → ℝ)
    {B : ℝ} (hB : 0≤B) (hf : ∀k∈s,f k≤B) :
    (∑k∈s,(∏i,(scales k i)^(σ i))*f k)≤
      ((∏i,8*(N i+1):ℕ):ℝ)*(∏i,(4*((N i:ℝ)+1))^2)*B := by
  classical
  have hfac : 0≤∏i,(4*((N i:ℝ)+1))^2 := Finset.prod_nonneg (fun i _ => sq_nonneg _)
  calc
    _ ≤ ∑k∈s,(∏i,(4*((N i:ℝ)+1))^2)*B := by
      apply Finset.sum_le_sum
      intro k hk
      exact (mul_le_mul_of_nonneg_left (hf k hk)
        (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (scales_pos k i).le _))).trans
          (mul_le_mul_of_nonneg_right (BroadPhysicalPacketCount.factor_le (hs hk) σ hσ0 hσ2) hB)
    _ = (s.card:ℝ)*((∏i,(4*((N i:ℝ)+1))^2)*B) := by simp
    _ ≤ ((∏i,8*(N i+1):ℕ):ℝ)*((∏i,(4*((N i:ℝ)+1))^2)*B) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hfac hB)
      exact_mod_cast (Finset.card_le_card hs).trans (BroadPhysicalPacketCount.card_le N K)
    _ = _ := by ring

/-- Both original spectral error families can be summed together without losing
control of the free partition parameter K. -/
theorem norm_sum_pair_le {N : Fin 4 → ℕ} {K : ℕ} (s : Finset (Index 4))
    (hs : s⊆BroadPhysicalPacketCount.relevant N K) (σ : Fin 4 → ℝ)
    (hσ0 : ∀i,0≤σ i) (hσ2 : ∀i,σ i≤2) (E₀ E₁ : Index 4 → ℂ)
    {B : ℝ} (hB : 0≤B)
    (hE : ∀k∈s,‖E₀ k‖+‖E₁ k‖≤(∏i,(scales k i)^(σ i))*B) :
    ‖∑k∈s,E₀ k‖+‖∑k∈s,E₁ k‖≤
      ((∏i,8*(N i+1):ℕ):ℝ)*(∏i,(4*((N i:ℝ)+1))^2)*B := by
  calc
    _ ≤ (∑k∈s,‖E₀ k‖)+(∑k∈s,‖E₁ k‖) := add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ = ∑k∈s,(‖E₀ k‖+‖E₁ k‖) := (Finset.sum_add_distrib).symm
    _ ≤ ∑k∈s,(∏i,(scales k i)^(σ i))*B := Finset.sum_le_sum hE
    _ ≤ _ := sum_le s hs σ hσ0 hσ2 (fun _ => B) hB (fun _ _ => le_rfl)

end DirichletWeylBound.BroadPhysicalPacketSum
