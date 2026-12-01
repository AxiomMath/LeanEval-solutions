module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryWideJetLoss
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationarySampling
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonoscillatoryDyadicAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicScaleCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalSmallPhaseParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryDyadic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.StationaryWideDyadicAssembly
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson RescaledFourierProfile
open NonoscillatoryDyadicAssembly (Index primal dual modulus)
open TriplePhaseStationaryDyadic (heightScale)
open scoped ContDiff

/-- The enlarged centers forced by intersection with the smooth stationary cutoff. -/
def admissible (q T η : ℝ) (v : Index) : Prop :=
  q/2 ≤ modulus v ∧
  (∀ i, dual v i*DyadicPoisson.scales (primal v) i ≤ 16*heightScale (primal v)) ∧
  1 ≤ NormalizedMinusEstimate.argumentScale (primal v) (modulus v) ∧
  NormalizedMinusEstimate.volumeScale (primal v) ≤ q^3*T^3*q^η

theorem product_bound (n : DyadicSeries.Scale) {M : Fin 3 → ℝ} (hM : ∀ i, 0 ≤ M i)
    (hb : ∀ i, M i*DyadicPoisson.scales n i ≤ 16*heightScale n) :
    (∏ i, M i) ≤ 4096*heightScale n := by
  have hH := TriplePhaseStationaryDyadic.heightScale_pos n
  have hprod : (∏ i, M i)*heightScale n^2 ≤ 4096*heightScale n^3 := by
    have hh := Finset.prod_le_prod₀
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => mul_nonneg (hM i) (DyadicPoisson.scales_pos n i).le)
      (fun i _ => hb i)
    rw [Finset.prod_mul_distrib] at hh
    have hN : (∏ i, DyadicPoisson.scales n i) = heightScale n^2 := by
      rw [TriplePhaseStationaryDyadic.heightScale_sq]
      simp [NormalizedMinusEstimate.volumeScale,Fin.prod_univ_three]
    rw [hN] at hh
    norm_num [mul_pow] at hh
    exact hh
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hH)).mp
  calc
    _ ≤ 4096*heightScale n^3 := hprod
    _ = _ := by ring

/-- Complete actual arithmetic sampling over seven dyadic indices, eight frequency octants and two cosh signs.
Only genuine uniform profile derivatives remain to be supplied by a specified smooth family. -/
theorem exists_sum_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    {L : ℝ} (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T : ℝ, 1 ≤ T →
      ∀ S : Finset Index, (∀ v ∈ S, ∀ i, (2:ℝ)^(v i) ≤ (q:ℝ)^L) →
      (∀ v ∈ S, admissible q T η v) →
      ∀ F : Index → Bool → Signs → FourSpace → ℂ,
      (∀ v ∈ S, ∀ b e, ContDiff ℝ ∞ (F v b e)) →
      (∀ v ∈ S, ∀ b e, Function.support (F v b e) ⊆ FourierProfileGeometry.box) →
      ∀ J : ℝ, 0 ≤ J →
      (∀ v ∈ S, ∀ b e, ∀ j ≤ 13, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (F v b e) z‖ ≤ J*((modulus v)^2*T^2/heightScale (primal v))) →
      (∑ v ∈ S, ∑ b : Bool, ∑ e : Signs,
        ‖∑' w, StationarySampling.term χ e (modulus v) (dual v) (F v b e) w‖) ≤ K*J*T^4*(q:ℝ)^ε := by
  obtain ⟨η,K,hη,hη1,hK,hb⟩ := StationaryWideJetLoss.exists_bound hA hprime L hL (half_pos hε)
  obtain ⟨D,hD,hcount⟩ := DyadicScaleCount.exists_card_bound 7 hL (half_pos hε)
  refine ⟨η,16*K*D,hη,hη1,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T hT S hscale hadm F hF hs J hJ hj
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : (0:ℝ) < q := zero_lt_one.trans_le hq1
  have hpoint (v : Index) (hv : v ∈ S) (b : Bool) (e : Signs) :
      ‖∑' w, StationarySampling.term χ e (modulus v) (dual v) (F v b e) w‖ ≤
        K*J*T^4*(q:ℝ)^(ε/2) := by
    have ha := hadm v hv
    have hC : 0 < modulus v := pow_pos (by norm_num) _
    have hH := TriplePhaseStationaryDyadic.heightScale_pos (primal v)
    have hCH : modulus v ≤ heightScale (primal v) := by
      have hh := ha.2.2.1
      change 1 ≤ heightScale (primal v)/modulus v at hh
      simpa using (le_div_iff₀ hC).mp hh
    apply (StationarySampling.norm_sum_le χ hχ e hC.ne' (dual v) (hs v hv b e)).trans
    exact hb q hq2 hq χ hχ (signProduct q e) T (modulus v) (heightScale (primal v)) (dual v)
      hT hH ha.1 (hscale v hv 6) (fun i => one_le_pow₀ (by norm_num)) (fun i => hscale v hv _)
      hCH (product_bound _ (fun i => (pow_pos (by norm_num) _).le) ha.2.1)
      (PrincipalSmallPhaseParameters.sqrt_volume_le hq1 hT hη.le ha.2.2.2)
      (F v b e) (hF v hv b e) (hs v hv b e) J hJ (hj v hv b e)
  calc
    _ ≤ ∑ v ∈ S, ∑ _b : Bool, ∑ _e : Signs, K*J*T^4*(q:ℝ)^(ε/2) :=
      Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun e _ => hpoint v hv b e)))
    _ = (S.card:ℝ)*16*(K*J*T^4*(q:ℝ)^(ε/2)) := by simp [Signs]; ring
    _ ≤ (D*(q:ℝ)^(ε/2))*16*(K*J*T^4*(q:ℝ)^(ε/2)) := by
      gcongr
      exact hcount q hq1 S hscale
    _ = _ := by
      have he : (q:ℝ)^(ε/2)*(q:ℝ)^(ε/2) = (q:ℝ)^ε := by rw [← Real.rpow_add hq0]; congr 1; ring
      calc
        _ = (16*K*D)*J*T^4*((q:ℝ)^(ε/2)*(q:ℝ)^(ε/2)) := by ring
        _ = _ := by rw [he]

end DirichletWeylBound.StationaryWideDyadicAssembly
