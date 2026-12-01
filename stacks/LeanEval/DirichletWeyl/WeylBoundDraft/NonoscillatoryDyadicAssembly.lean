module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicScaleCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicMinusFourierCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicFourierCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NonoscillatoryDyadicAssembly
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open RescaledFourierProfile DyadicFourierCutoff
open ActualNonoscillatoryBound (plusResidual)
open ActualMinusNonoscillatoryBound (minusResidual)

abbrev Index := Fin 7 → ℕ

def primal (v : Index) : DyadicSeries.Scale := ((v 0,v 1),v 2)
def dual (v : Index) : Fin 3 → ℝ := fun i => (2:ℝ)^(v ⟨i.val+3,by omega⟩)
def modulus (v : Index) : ℝ := (2:ℝ)^(v 6)

def admissible (q T η : ℝ) (v : Index) : Prop :=
  NormalizedMinusEstimate.argumentScale (primal v) (modulus v) ≤ T^2*q^η ∧
  ∀ i, frequencyScale (primal v) (dual v) (modulus v) i ≤ q^η

/-- The actual normalized residual, with the inverse-square modulus window. -/
def block {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (v : Index) (e : Signs) : ℂ :=
  (plusResidual χ T d (primal v) e (dual v) (modulus v) modulusWindow +
   minusResidual χ T d (primal v) e (dual v) (modulus v) modulusWindow) /
    ((q:ℂ)*(modulus v:ℂ)^2)

/-- The sum of the two separate residual norms; no cancellation is used. -/
def mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (v : Index) (e : Signs) : ℝ :=
  (‖plusResidual χ T d (primal v) e (dual v) (modulus v) modulusWindow‖ +
   ‖minusResidual χ T d (primal v) e (dual v) (modulus v) modulusWindow‖) /
    ((q:ℝ)*(modulus v)^2)

theorem norm_block_le_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (v : Index) (e : Signs) : ‖block χ T d v e‖ ≤ mass χ T d v e := by
  have hC : 0 < modulus v := pow_pos (by norm_num) _
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  simp only [block,mass,norm_div,norm_mul,norm_pow,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)

/-- Actual dyadic nonoscillatory residuals, summed over all seven scale indices
and all eight signs, cost only an arbitrary conductor power.
Principal terms and complementary ranges are still separate obligations. -/
theorem exists_sum_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    {L : ℝ} (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ S : Finset Index, (∀ v ∈ S, ∀ i, (2:ℝ)^(v i) ≤ (q:ℝ)^L) →
      (∀ v ∈ S, admissible q T η v) →
      (∑ v ∈ S, ∑ e : Signs, mass χ T d v e) ≤ K*T^26*(q:ℝ)^ε := by
  obtain ⟨ηp,Kp,hηp,hηp1,hKp,hp⟩ := DyadicFourierCutoff.exists_modulus_block_bound hA hprime L hL (half_pos hε)
  obtain ⟨ηm,Km,hηm,hηm1,hKm,hm⟩ := DyadicMinusFourierCutoff.exists_modulus_block_bound hA hprime L hL (half_pos hε)
  obtain ⟨D,hD,hcount⟩ := DyadicScaleCount.exists_card_bound 7 hL (half_pos hε)
  let η := min ηp ηm
  refine ⟨η,8*(Kp+Km)*D,lt_min hηp hηm,(min_le_left _ _).trans hηp1,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd S hscale hadm
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : (0:ℝ) < q := zero_lt_one.trans_le hq1
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hTp : T^17 ≤ T^26 := pow_le_pow_right₀ hT (by norm_num)
  have hpoint (v : Index) (hv : v ∈ S) (e : Signs) :
      mass χ T d v e ≤ (Kp+Km)*T^26*(q:ℝ)^(ε/2) := by
    have hM : ∀ i, 0 < dual v i := fun i => pow_pos (by norm_num) _
    have hC : 0 < modulus v := pow_pos (by norm_num) _
    have hCp : modulus v ≤ (q:ℝ)^L := hscale v hv 6
    have ha := hadm v hv
    have hep : (q:ℝ)^η ≤ (q:ℝ)^ηp := Real.rpow_le_rpow_of_exponent_le hq1 (min_le_left _ _)
    have hem : (q:ℝ)^η ≤ (q:ℝ)^ηm := Real.rpow_le_rpow_of_exponent_le hq1 (min_le_right _ _)
    have hp' := hp q hq2 hq χ hχ T d hT hTq hd (primal v) e (dual v) (modulus v) hM hC hCp
      (ha.1.trans (mul_le_mul_of_nonneg_left hep (sq_nonneg T))) (fun i => (ha.2 i).trans hep)
    have hm' := hm q hq2 hq χ hχ T d hT hTq hd (primal v) e (dual v) (modulus v) hM hC hCp
      (ha.1.trans (mul_le_mul_of_nonneg_left hem (sq_nonneg T))) (fun i => (ha.2 i).trans hem)
    calc
      _ = ‖plusResidual χ T d (primal v) e (dual v) (modulus v) modulusWindow‖ / ((q:ℝ)*(modulus v)^2) +
        ‖minusResidual χ T d (primal v) e (dual v) (modulus v) modulusWindow‖ / ((q:ℝ)*(modulus v)^2) := by
          rw [mass,add_div]
      _ ≤ Kp*T^17*(q:ℝ)^(ε/2)+Km*T^26*(q:ℝ)^(ε/2) := add_le_add hp' hm'
      _ ≤ Kp*T^26*(q:ℝ)^(ε/2)+Km*T^26*(q:ℝ)^(ε/2) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ v ∈ S, ∑ _e : Signs, (Kp+Km)*T^26*(q:ℝ)^(ε/2) := by
      apply Finset.sum_le_sum
      intro v hv
      exact Finset.sum_le_sum (fun e _ => hpoint v hv e)
    _ = (S.card:ℝ)*8*((Kp+Km)*T^26*(q:ℝ)^(ε/2)) := by simp [Signs]; ring
    _ ≤ (D*(q:ℝ)^(ε/2))*8*((Kp+Km)*T^26*(q:ℝ)^(ε/2)) := by
      gcongr
      exact hcount q hq1 S hscale
    _ = _ := by
      have he : (q:ℝ)^(ε/2)*(q:ℝ)^(ε/2) = (q:ℝ)^ε := by rw [← Real.rpow_add hq0]; congr 1; ring
      calc
        _ = (8*(Kp+Km)*D)*T^26*((q:ℝ)^(ε/2)*(q:ℝ)^(ε/2)) := by ring
        _ = _ := by rw [he]

end DirichletWeylBound.NonoscillatoryDyadicAssembly
