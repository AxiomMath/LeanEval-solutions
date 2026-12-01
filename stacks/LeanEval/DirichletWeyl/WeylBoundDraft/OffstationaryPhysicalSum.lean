module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryPhysicalBlock
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonoscillatoryDyadicAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicScaleCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OffstationaryPhysicalSum
open Complex Real MeasureTheory Set HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus)

/-- Genuine large oscillation on the actual complementary-modulus band. -/
def largeOscillation (q : ℕ) (κ : ℝ) (v : Index) : Prop :=
  ∀ w∈StationaryRemainderRange.band q (dual v) (modulus v),
    (q:ℝ)^κ≤NormalizedMinusEstimate.argumentScale (primal v) (StationaryRemainderRange.modulus q w)

def mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (S : Finset Index)
    (a : Index → Bool → Signs → GlobalHSeries.Index → ℂ) : ℝ :=
  ∑ v∈S, OffstationaryPhysicalBlock.mass χ T d (primal v) (dual v) (modulus v) (a v)

def error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (S : Finset Index)
    (a : Index → Bool → Signs → GlobalHSeries.Index → ℂ) : ℂ :=
  ∑ v∈S, ∑ b : Bool, ∑ e : Signs, ∑ w∈StationaryRemainderRange.band q (dual v) (modulus v),
    OffstationaryPhysicalBlock.term χ T d (SignedPoissonMellin.sign b) (primal v) e (dual v) (modulus v) (a v b e) w

theorem norm_error_le_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (S : Finset Index) (a : Index → Bool → Signs → GlobalHSeries.Index → ℂ) :
    ‖error χ T d S a‖≤mass χ T d S a := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro v _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro b _
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun e _ => norm_sum_le _ _)

/-- Actual complete arithmetic and all dyadic/frequency/modulus/sign sums have arbitrary conductor saving.
The bounded partition weights are allowed to depend on all physical data; no cancellation premise is used. -/
theorem exists_conductor_saving {L κ B : ℝ} (hL : 0≤L) (hκ : 0<κ) :
    ∃ K : ℝ, 0<K ∧ ∀ (q : ℕ) [NeZero q], 2≤q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1≤T → T≤q → 0<d →
      ∀ S : Finset Index, (∀ v∈S, ∀ i, (2:ℝ)^(v i)≤(q:ℝ)^L) →
        (∀ v∈S, largeOscillation q κ v) →
      ∀ a : Index → Bool → Signs → GlobalHSeries.Index → ℂ,
        (∀ v∈S, ∀ b e, ∀ w∈StationaryRemainderRange.band q (dual v) (modulus v), ‖a v b e w‖≤1) →
        mass χ T d S a≤K*(q:ℝ)^(-B) ∧ ‖error χ T d S a‖≤K*(q:ℝ)^(-B) := by
  obtain ⟨N,hN⟩ := StationaryRemainderPowers.exists_order (L := L) (B := B) hκ
  obtain ⟨K,hK,hKb⟩ := OffstationaryPhysicalBlock.exists_mass_bound N L κ hκ.le
  obtain ⟨D,hD,hDb⟩ := DyadicScaleCount.exists_card_bound 7 hL (by norm_num : (0:ℝ)<1)
  refine ⟨D*K,mul_pos hD hK,?_⟩
  intro q _ hq2 χ hχ T d hT hTq hd S hscale hX a ha
  have hq : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hpoint (v : Index) (hv : v∈S) :
      OffstationaryPhysicalBlock.mass χ T d (primal v) (dual v) (modulus v) (a v) ≤
        K*(q:ℝ)^(7*L+2-κ*((N:ℝ)+2)) := by
    apply hKb χ hχ T d (primal v) (dual v) (modulus v) hT hTq hd
      (fun i => pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
    · intro i
      fin_cases i <;> exact hscale v hv _
    · exact fun i => hscale v hv _
    · exact hscale v hv 6
    · exact hX v hv
    · exact ha v hv
  have hm : mass χ T d S a≤D*K*(q:ℝ)^(-B) := by
    unfold mass
    calc
      _ ≤ ∑ _v∈S, K*(q:ℝ)^(7*L+2-κ*((N:ℝ)+2)) := Finset.sum_le_sum hpoint
      _ = (S.card:ℝ)*(K*(q:ℝ)^(7*L+2-κ*((N:ℝ)+2))) := by simp
      _ ≤ (D*(q:ℝ))*(K*(q:ℝ)^(7*L+2-κ*((N:ℝ)+2))) := by
        apply mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa only [Real.rpow_one] using hDb (q:ℝ) hq S hscale
      _ = D*K*((q:ℝ)*(q:ℝ)^(7*L+2-κ*((N:ℝ)+2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (StationaryRemainderPowers.saving hq hN) (mul_nonneg hD.le hK.le)
  exact ⟨hm,(norm_error_le_mass χ T d S a).trans hm⟩

end DirichletWeylBound.OffstationaryPhysicalSum
