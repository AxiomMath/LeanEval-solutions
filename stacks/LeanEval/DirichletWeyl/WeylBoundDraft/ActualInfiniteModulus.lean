module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UncutModulusDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualInfiniteModulus
open PositivePowerLattice UncutModulusDecay

/-- The original off-diagonal series before any primal, d, frequency, or modulus truncation. -/
def value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℂ :=
  ∑'v : Index,(term χ T false v+term χ T true v)

/-- Restrict only the original positive modulus multiplier; d and all three primal variables remain infinite. -/
def restricted {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T R : ℝ) : ℂ :=
  ∑'v : Index,if (v.1:ℝ)≤R then term χ T false v+term χ T true v else 0

/-- Joint absolute convergence of both original signs for every T>=1. No finite-field cancellation is used. -/
theorem summable_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 1≤T) :
    Summable (fun v : Index => ‖term χ T false v‖+‖term χ T true v‖) := by
  obtain ⟨C,hC,hb⟩ := exists_term_pair_bound
  exact ((summable_weight (by norm_num : (1:ℝ)<3/2) (by norm_num : (1:ℝ)<7/4)).mul_left (C*T^9*(q:ℝ)^6)).of_nonneg_of_le
    (fun v => add_nonneg (norm_nonneg _) (norm_nonneg _)) (hb χ T hT)

/-- Arbitrary q-saving of the full original modulus tail, summed over all d and primal points. -/
theorem exists_cutoff (B : ℝ) : ∃M : ℕ,∃K : ℝ,0<K ∧
    ∀{q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),1≤T → T≤q →
      (∀b : Bool,Summable (fun v : Index => ‖term χ T b v‖) ∧
        (∑'v : Index,‖PositivePowerLattice.tail ((q:ℝ)^M) (term χ T b) v‖)≤K*(q:ℝ)^(-B)) ∧
      ‖value χ T-restricted χ T ((q:ℝ)^M)‖≤K*(q:ℝ)^(-B) := by
  obtain ⟨C,hC,hb⟩ := exists_term_pair_bound
  obtain ⟨M,K,hK,hcut⟩ := PositivePowerLattice.exists_cutoff
    (by norm_num : (1:ℝ)<5/4) (by norm_num : (1:ℝ)<7/4)
    (by norm_num : (0:ℝ)<1/4) 15 B C hC
  refine ⟨M,K,hK,?_⟩
  intro q _ χ T hT hTq
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hbound (v : Index) : ‖term χ T false v‖+‖term χ T true v‖≤
      C*(q:ℝ)^(15:ℝ)*weight (5/4+1/4) (7/4) v := by
    calc
      _ ≤ C*T^9*(q:ℝ)^6*weight (3/2) (7/4) v := hb χ T hT v
      _ ≤ C*(q:ℝ)^9*(q:ℝ)^6*weight (3/2) (7/4) v := by
        gcongr
        exact (weight_pos _ _ _).le
      _ = _ := by
        norm_num only [Real.rpow_natCast,Real.rpow_ofNat,show (5/4+1/4:ℝ)=3/2 by norm_num]
        ring
  constructor
  · intro b
    have he (v : Index) : ‖term χ T b v‖≤C*(q:ℝ)^(15:ℝ)*weight (5/4+1/4) (7/4) v := by
      have h := hbound v
      cases b <;> nlinarith [norm_nonneg (term χ T false v),norm_nonneg (term χ T true v)]
    have h := hcut (q:ℝ) hq (term χ T b) he
    exact ⟨h.1,h.2.1⟩
  · exact (hcut (q:ℝ) hq (fun v => term χ T false v+term χ T true v)
      (fun v => (norm_add_le _ _).trans (hbound v))).2.2

end DirichletWeylBound.ActualInfiniteModulus
