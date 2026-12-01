module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortExplicitFrequency
open AdmissibleShortDyadicPoisson FrequencyLatticeTail OffstationaryLattice

/-- A literal frequency exponent, selected before all character and analytic parameters. -/
def order (L B : ℝ) : ℕ := ⌈(90*L+15+B)/2⌉₊

lemma order_saving (L B : ℝ) : 90*L+15+B≤2*(order L B:ℝ) := by
  have h := Nat.le_ceil ((90*L+15+B)/2)
  dsimp [order]
  linarith

/-- Full integer-frequency cube approximation with an explicit polynomial exponent. -/
theorem exists_error (L B : ℝ) (hL : 0≤L) : ∃ C : ℝ,0<C ∧
    ∀(q r : ℕ)[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ d : ℝ)
      (n : DyadicSeries.Scale),1≤T → 1≤Δ → Δ^2≤T → 0<d →
      ((q*r:ℕ):ℝ)≤((q:ℝ)*T)^L → (∀i,DyadicPoisson.scales n i≤((q:ℝ)*T)^L) → ∀b : Bool,
      ‖(∑'m,term (r:=r) χ T Δ d n b m)-
        ∑m∈box (((q:ℝ)*T)^(order L B:ℝ)),term (r:=r) χ T Δ d n b m‖≤C*((q:ℝ)*T)^(-B) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortUniformLattice.explicit_lattice_bound L hL
  let S : ℝ := ∑'m : Fin 3→ℤ,weight m
  have hS : 0≤S := tsum_nonneg (fun m => (weight_pos m).le)
  refine ⟨C*(S+1),by positivity,?_⟩
  intro q r _ _ χ T Δ d n hT hΔ hDT hd hc hn b
  have hQ := ShortUniformScales.qT_one (q:=q) hT
  have hQ0 := zero_lt_one.trans_le hQ
  have hf (m : Fin 3→ℤ) : ‖term (r:=r) χ T Δ d n b m‖≤
      C*((q:ℝ)*T)^(90*L+15)*(weight m)^2 :=
    (AdmissibleShortCompleteSumBound.norm_term_le χ T Δ d n b m).trans
      (hb q χ T Δ d _ n hT hΔ hDT hd
        (by exact_mod_cast (NeZero.one_le : 1≤q*r)) hc hn b m)
  have hs := (absolute_summability (r:=r) χ T (zero_lt_one.trans_le hΔ) hd n b).2
  rw [decomposition hs.of_norm,add_sub_cancel_left]
  calc
    _ ≤ ∑'m,‖tail (((q:ℝ)*T)^(order L B:ℝ)) (term (r:=r) χ T Δ d n b) m‖ :=
      norm_tsum_le_tsum_norm (summable_norm_tail hs _)
    _ ≤ (C*((q:ℝ)*T)^(90*L+15))*(((q:ℝ)*T)^(order L B:ℝ))⁻¹^2*S :=
      sum_norm_tail_le (by positivity) (by positivity) hf
    _ = C*S*(((q:ℝ)*T)^(90*L+15)*(((q:ℝ)*T)^(order L B:ℝ))⁻¹^2) := by ring
    _ ≤ C*S*((q:ℝ)*T)^(-B) := mul_le_mul_of_nonneg_left
      (FrequencyCutoffPowers.saving hQ (order_saving L B)) (by positivity)
    _ ≤ _ := by gcongr;linarith

end DirichletWeylBound.AdmissibleShortExplicitFrequency
