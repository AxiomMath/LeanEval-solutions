module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFrequencyOrderBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortMaskedFrequency
open AdmissibleShortDyadicPoisson FrequencyLatticeTail OffstationaryLattice

/-- Absolute original dual-frequency tail with an arbitrary bounded mask, including all zero strata. -/
theorem exists_bound (L B : ℝ) (hL : 0≤L) (N : ℕ)
    (hN : 90*L+15+B≤2*(N:ℝ)) : ∃C : ℝ,0<C ∧
    ∀(q r : ℕ)[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ d : ℝ)
      (n : DyadicSeries.Scale),1≤T → 1≤Δ → Δ^2≤T → 0<d →
      ((q*r:ℕ):ℝ)≤((q:ℝ)*T)^L → (∀i,DyadicPoisson.scales n i≤((q:ℝ)*T)^L) → ∀b : Bool,
      ∀ω : (Fin 3→ℤ)→ℂ,(∀m,‖ω m‖≤1) → (∀m∈box (((q:ℝ)*T)^(N:ℝ)),ω m=0) →
      (∑'m,‖ω m*term (r:=r) χ T Δ d n b m‖)≤C*((q:ℝ)*T)^(-B) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortUniformLattice.explicit_lattice_bound L hL
  let S : ℝ := ∑'m : Fin 3→ℤ,weight m
  have hS : 0≤S := tsum_nonneg (fun m => (weight_pos m).le)
  refine ⟨C*(S+1),by positivity,?_⟩
  intro q r _ _ χ T Δ d n hT hΔ hDT hd hc hn b ω hω hzero
  have hQ := ShortUniformScales.qT_one (q:=q) hT
  have hf (m : Fin 3→ℤ) : ‖ω m*term (r:=r) χ T Δ d n b m‖≤
      C*((q:ℝ)*T)^(90*L+15)*(weight m)^2 := by
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hω m)).trans
    exact (AdmissibleShortCompleteSumBound.norm_term_le χ T Δ d n b m).trans
      (hb q χ T Δ d _ n hT hΔ hDT hd
        (by exact_mod_cast (NeZero.one_le : 1≤q*r)) hc hn b m)
  have he : tail (((q:ℝ)*T)^(N:ℝ)) (fun m=>ω m*term (r:=r) χ T Δ d n b m)=
      fun m=>ω m*term (r:=r) χ T Δ d n b m := by
    funext m
    unfold tail
    split_ifs with hm
    · rw [hzero m hm,zero_mul]
    · rfl
  have hh := sum_norm_tail_le (by positivity : 0≤C*((q:ℝ)*T)^(90*L+15))
    (by positivity : 0<((q:ℝ)*T)^(N:ℝ)) hf
  rw [he] at hh
  apply hh.trans
  calc
    _ = C*S*(((q:ℝ)*T)^(90*L+15)*(((q:ℝ)*T)^(N:ℝ))⁻¹^2) := by ring
    _ ≤ C*S*((q:ℝ)*T)^(-B) := mul_le_mul_of_nonneg_left
      (FrequencyCutoffPowers.saving hQ hN) (by positivity)
    _ ≤ _ := by gcongr;linarith
end DirichletWeylBound.AdmissibleShortMaskedFrequency
