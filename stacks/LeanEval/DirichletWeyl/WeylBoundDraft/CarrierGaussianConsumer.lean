module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierGaussianAllOrder
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPacketConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierGaussianConsumer
open AdmissibleShortGaussianPhysical

/-- All-order actual Gaussian carrier bound: the genuine finite physical jet premise is fully
discharged, including both original carriers and the full X^-3/2 spatial normalization. -/
theorem exists_bound (N : ℕ) (B : ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ) :
    ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (κ : ℝ → ℂ),
    ContDiff ℝ ∞ κ → Function.support κ ⊆ Icc (-2:ℝ) 2 →
    ∀ R H σ ξ T Δ b Y₁ Y₂ X A : ℝ, ∀ a : Fin 3 → ℝ,
    0<R → R≤1 → 0<H → σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 1≤X → 0≤A → a∈S →
    |4*Real.pi*σ*ξ*R/H|≤B → |-2*b/H|≤B →
    (∀ v : ℝ, v/R∈tsupport κ → H/2≤|CarrierResidualPhase.slope σ ξ b v|) →
    (∀ k≤N, ∀ u : ℝ, ‖iteratedDeriv k κ u‖≤A) →
    ‖∫ v : ℝ, κ (v/R)*CoshResidualPhase.factor (σ*ξ) v*
        (ShortPacketIdentity.centerPhase (-1) b v*physical χ j l m σ (-1) T Δ b Y₁ Y₂ X a v)‖≤
      C*A*X^(-3/2:ℝ)*R*((1+Δ*R)/(H*R))^N := by
  obtain ⟨C,hC,hb⟩ := CarrierPacketConsumer.exists_bound N B
  obtain ⟨D,hD,hp⟩ := CarrierGaussianAllOrder.exists_jet_bound (-2) 2 hS 0 N j l m
  refine ⟨C*D,by positivity,?_⟩
  intro q χ κ hκ hs R H σ ξ T Δ b Y₁ Y₂ X A a hR hR1 hH hσ hΔ hDT hbt hX hA ha hr hc hgap hk
  have hj (k : ℕ) (hk : k≤N) (v : ℝ) (hv : v∈Icc (-2*R) (2*R)) :
      ‖iteratedDeriv k (physical χ j l m σ (-1) T Δ b Y₁ Y₂ X a) v‖≤D*X^(-3/2:ℝ)*Δ^k := by
    have hv' : v∈Icc (-2:ℝ) 2 := ⟨by nlinarith [hv.1],by nlinarith [hv.2]⟩
    have h := hp χ σ (-1) T Δ b X Y₁ Y₂ v a hσ (by norm_num) hΔ hDT hbt hX hv' ha k hk
    simpa only [pow_zero,div_one,mul_assoc,mul_comm,mul_left_comm] using h
  have h := hb χ j l m κ hκ hs R H σ ξ T Δ b Y₁ Y₂ X A D a
    hR hR1 hH hΔ hDT hbt (by linarith) hA hD.le hr hc hgap hk hj
  exact h.trans_eq (by ring)

/-- For a fixed genuine smooth compact cutoff, all its finite seminorms are constructed too.
Only the explicit physical parameters and geometric nonstationarity remain as hypotheses. -/
theorem exists_fixed_cutoff_bound (N : ℕ) (B : ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S)
    (j l m : ℕ) (κ : ℝ → ℂ) (hκ : ContDiff ℝ ∞ κ) (hs : Function.support κ ⊆ Icc (-2:ℝ) 2) :
    ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
    ∀ R H σ ξ T Δ b Y₁ Y₂ X : ℝ, ∀ a : Fin 3 → ℝ,
    0<R → R≤1 → 0<H → σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 1≤X → a∈S →
    |4*Real.pi*σ*ξ*R/H|≤B → |-2*b/H|≤B →
    (∀ v : ℝ, v/R∈tsupport κ → H/2≤|CarrierResidualPhase.slope σ ξ b v|) →
    ‖∫ v : ℝ, κ (v/R)*CoshResidualPhase.factor (σ*ξ) v*
        (ShortPacketIdentity.centerPhase (-1) b v*physical χ j l m σ (-1) T Δ b Y₁ Y₂ X a v)‖≤
      C*X^(-3/2:ℝ)*R*((1+Δ*R)/(H*R))^N := by
  obtain ⟨C,hC,hb⟩ := exists_bound N B hS j l m
  have hcompact : HasCompactSupport κ :=
    (isCompact_Icc : IsCompact (Icc (-2:ℝ) 2)).of_isClosed_subset (isClosed_tsupport κ) (closure_minimal hs isClosed_Icc)
  have hAex : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k κ x‖ ≤ C := fun k =>
    ((hκ.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hcompact.iteratedFDeriv k))
  choose Ck hCk using hAex
  set A : ℝ := ∑ k ∈ Finset.range (N+1), |Ck k| with hAdef
  have ha : ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k κ x‖ ≤ A := fun k hk x =>
    (hCk k x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |Ck k|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))))
  have hA : 0 < A + 1 := by
    have : 0 ≤ A := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    linarith
  refine ⟨C*(A+1),mul_pos hC hA,?_⟩
  intro q χ R H σ ξ T Δ b Y₁ Y₂ X a hR hR1 hH hσ hΔ hDT hbt hX haS hr hc hgap
  have hk (k : ℕ) (hk : k≤N) (u : ℝ) : ‖iteratedDeriv k κ u‖≤A+1 := by
    rw [←norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (ha k hk u).trans (by linarith)
  exact hb χ κ hκ hs R H σ ξ T Δ b Y₁ Y₂ X (A+1) a hR hR1 hH hσ hΔ hDT hbt hX
    hA.le haS hr hc hgap hk

/-- The literal full Gaussian packet is nonstationary on an actual compact cutoff outside the
physical T/X annulus. All amplitude, cutoff and reciprocal estimates are discharged. -/
theorem exists_off_annulus_bound (N : ℕ) (B : ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S)
    (j l m : ℕ) (κ : ℝ → ℂ) (hκ : ContDiff ℝ ∞ κ) (hs : Function.support κ ⊆ Icc (-2:ℝ) 2) :
    ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
    ∀ α β R H σ ξ T Δ b Y₁ Y₂ X : ℝ, ∀ a : Fin 3 → ℝ,
    0<α → 0<β → 0<R → R≤1/2 → 0<H → σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 1≤X → a∈S →
    α*X≤ξ → ξ≤β*X → H≤2*CarrierSlopeLocalization.constant α β*T →
    |4*Real.pi*σ*ξ*R/H|≤B → |-2*b/H|≤B →
    (∀ u∈tsupport κ, |R*u|≤T/(CarrierSlopeBounds.upper β*X) ∨
      4*T/(CarrierSlopeBounds.lower α*X)≤|R*u|) →
    ‖∫ v : ℝ, κ (v/R)*CoshResidualPhase.factor (σ*ξ) v*
        (ShortPacketIdentity.centerPhase (-1) b v*physical χ j l m σ (-1) T Δ b Y₁ Y₂ X a v)‖≤
      C*X^(-3/2:ℝ)*R*((1+Δ*R)/(H*R))^N := by
  obtain ⟨C,hC,hb⟩ := exists_fixed_cutoff_bound N B hS j l m κ hκ hs
  refine ⟨C,hC,?_⟩
  intro q χ α β R H σ ξ T Δ b Y₁ Y₂ X a hα hβ hR hRhalf hH hσ hΔ hDT hbt hX ha hξlo hξhi hH' hr hc hoff
  exact hb χ R H σ ξ T Δ b Y₁ Y₂ X a hR (by linarith) hH hσ hΔ hDT hbt hX ha hr hc
    (CarrierPacketConsumer.geometric_slope hs hα hβ (by linarith) hξlo hξhi hσ hbt hR hRhalf hH' hoff)

end DirichletWeylBound.CarrierGaussianConsumer
