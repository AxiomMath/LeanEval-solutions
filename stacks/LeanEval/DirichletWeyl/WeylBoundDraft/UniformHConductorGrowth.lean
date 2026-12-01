module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HCoarseGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.DualAllPrimes

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.UniformHConductorGrowth
open Complex Real GlobalZAllPrimes DualLProduct

/-- The nonprincipal averaging cardinality never exceeds its literal totient denominator. -/
lemma card_nonprincipal_le (q : ℕ) [NeZero q] :
    Nat.card (Nonprincipal q) ≤ q.totient := by
  classical
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ Fintype.card (DirichletCharacter ℂ q) := Fintype.card_subtype_le _
    _ = Nat.card (DirichletCharacter ℂ q) := Nat.card_eq_fintype_card.symm
    _ = _ := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

/-- A coarse but uniform conductor bound for the actual signed nonprincipal
H expression. The genuine prime-field cancellation premise is retained.
This polynomial cost is intended for rapidly decaying spectrum remainders. -/
theorem exists_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (a ε : ℝ) (ha : 1/2 < a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (w : (ZMod q)ˣ) (s : Fin 4 → ℂ),
      (∀ i, a ≤ (s i).re) →
      ‖SignedHDual.nonprincipal χ w s‖ ≤ C * (q : ℝ)^(11/2+ε) * ‖s‖^4 := by
  classical
  obtain ⟨D, hD, hd⟩ := DualAllPrimes.exists_naturalSeries_bound hA hprime a ε ha hε
  let K : ℝ := rightLineMajorant (2*a) / a^4
  have ha0 : 0 < a := by linarith
  have hK : 0 ≤ K := div_nonneg (rightLineMajorant_nonneg _) (by positivity)
  refine ⟨D * (K + 1), by positivity, ?_⟩
  intro q inst hq χ hχ w s hs
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hφ0 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hb (ψ : Nonprincipal q) :
      ‖ψ.val (w : ZMod q) * naturalSeries ψ.val χ s‖ ≤ D * (q : ℝ)^(3/2+ε) := by
    rw [SignedHDual.norm_coefficient]
    exact hd q hq ψ.val χ hχ s hs
  have hr (ψ : Nonprincipal q) :
      ‖DualLRatio.ratio ψ.val s‖ ≤ K * (q : ℝ)^4 * ‖s‖^4 := by
    apply (HCoarseGrowth.norm_ratio_le ψ ha s hs).trans_eq
    dsimp [K]
    rw [div_pow]
    ring
  have hcard : (Fintype.card (Nonprincipal q) : ℝ) ≤ q.totient := by
    exact_mod_cast (show Fintype.card (Nonprincipal q) ≤ q.totient by
      simpa only [Nat.card_eq_fintype_card] using card_nonprincipal_le q)
  have hp : (q : ℝ)^(11/2+ε) = (q : ℝ)^(3/2+ε) * (q : ℝ)^4 := by
    rw [show (11/2+ε : ℝ) = (3/2+ε)+4 by ring, Real.rpow_add hq0, Real.rpow_ofNat]
  calc
    _ ≤ (q.totient : ℝ)⁻¹ * (D * (q : ℝ)^(3/2+ε)) *
        ∑ ψ : Nonprincipal q, ‖DualLRatio.ratio ψ.val s‖ :=
      DualMomentTransfer.norm_average_le _ s hb
    _ ≤ (q.totient : ℝ)⁻¹ * (D * (q : ℝ)^(3/2+ε)) *
        ∑ _ψ : Nonprincipal q, K * (q : ℝ)^4 * ‖s‖^4 := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ψ _ => hr ψ))
      positivity
    _ = (q.totient : ℝ)⁻¹ * (D * (q : ℝ)^(3/2+ε)) *
        ((Fintype.card (Nonprincipal q) : ℝ) * (K * (q : ℝ)^4 * ‖s‖^4)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (q.totient : ℝ)⁻¹ * (D * (q : ℝ)^(3/2+ε)) *
        ((q.totient : ℝ) * (K * (q : ℝ)^4 * ‖s‖^4)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity)
    _ = (D * K) * (q : ℝ)^(11/2+ε) * ‖s‖^4 := by
      rw [hp]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith

end DirichletWeylBound.UniformHConductorGrowth
