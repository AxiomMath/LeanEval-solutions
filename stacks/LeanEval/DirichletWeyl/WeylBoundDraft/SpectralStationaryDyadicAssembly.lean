module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralStationaryLoss
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonoscillatoryDyadicAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicScaleCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SpectralStationaryDyadicAssembly
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus)

/-- Actual large-phase scale conditions, without a restriction on the dyadic frequency centers. -/
def admissible (q T η : ℝ) (v : Index) : Prop :=
  q/2 ≤ modulus v ∧
  T^2 ≤ NormalizedMinusEstimate.argumentScale (primal v) (modulus v) ∧
  NormalizedMinusEstimate.volumeScale (primal v) ≤ q^3*T^3*q^η

/-- Literal complete-arithmetic sampling of the smooth localized finite stationary main. -/
def block (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (v : Index) (b : Bool) (e : Signs) : ℂ :=
  ∑' w, StationarySampling.term χ e (modulus v) (dual v)
    (SpectralStationaryPhysical.profile χ T d (modulus v) (SignedPoissonMellin.sign b) (primal v)
      (HActualMellin.realSigns e) (dual v) R P) w

/-- Every finite coefficient and every transition box are retained over all seven dyadic indices,
eight frequency octants, and both cosh signs. -/
theorem exists_sum_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (R P : ℕ) {L : ℝ} (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → 0 < d →
      ∀ S : Finset Index, (∀ v ∈ S, ∀ i, (2:ℝ)^(v i) ≤ (q:ℝ)^L) →
      (∀ v ∈ S, admissible q T η v) →
      (∑ v ∈ S, ∑ b : Bool, ∑ e : Signs, ‖block R P χ T d v b e‖) ≤ K*T^4*(q:ℝ)^ε ∧
      ‖∑ v ∈ S, ∑ b : Bool, ∑ e : Signs, block R P χ T d v b e‖ ≤ K*T^4*(q:ℝ)^ε := by
  obtain ⟨η,K,hη,hη1,hK,hb⟩ := SpectralStationaryLoss.exists_bound hA hprime R P L hL (half_pos hε)
  obtain ⟨D,hD,hcount⟩ := DyadicScaleCount.exists_card_bound 7 hL (half_pos hε)
  refine ⟨η,16*K*D,hη,hη1,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d hT hd S hscale hadm
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : (0:ℝ) < q := zero_lt_one.trans_le hq1
  have hpoint (v : Index) (hv : v ∈ S) (b : Bool) (e : Signs) :
      ‖block R P χ T d v b e‖ ≤ K*T^4*(q:ℝ)^(ε/2) := by
    have ha := hadm v hv
    exact hb q hq2 hq χ hχ T d (modulus v) b e (primal v) (dual v) hT hd ha.1
      (hscale v hv 6) (fun i => one_le_pow₀ (by norm_num))
      (fun i => hscale v hv _) ha.2.1 ha.2.2
  have hmass : (∑ v ∈ S, ∑ b : Bool, ∑ e : Signs, ‖block R P χ T d v b e‖) ≤
      (16*K*D)*T^4*(q:ℝ)^ε := by
    calc
      _ ≤ ∑ v ∈ S, ∑ _b : Bool, ∑ _e : Signs, K*T^4*(q:ℝ)^(ε/2) :=
        Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun e _ => hpoint v hv b e)))
      _ = (S.card:ℝ)*16*(K*T^4*(q:ℝ)^(ε/2)) := by simp [Signs]; ring
      _ ≤ (D*(q:ℝ)^(ε/2))*16*(K*T^4*(q:ℝ)^(ε/2)) := by
        gcongr
        exact hcount q hq1 S hscale
      _ = _ := by
        have he : (q:ℝ)^(ε/2)*(q:ℝ)^(ε/2) = (q:ℝ)^ε := by rw [← Real.rpow_add hq0]; congr 1; ring
        calc
          _ = (16*K*D)*T^4*((q:ℝ)^(ε/2)*(q:ℝ)^(ε/2)) := by ring
          _ = _ := by rw [he]
  refine ⟨hmass,?_⟩
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b _ => norm_sum_le _ _))))).trans hmass

end DirichletWeylBound.SpectralStationaryDyadicAssembly
