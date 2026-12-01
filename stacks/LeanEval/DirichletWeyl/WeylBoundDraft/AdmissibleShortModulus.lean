module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPrimal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortModulus
open Complex MeasureTheory AdmissibleShortPrimal PositivePowerLattice

/-- The literal positive-modulus tail c=q*r>Q^L, with Q=q*T. -/
def tail {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool)
    (T Δ : ℝ) (M : ℕ) (v : Index) : ℂ :=
  if ((q:ℝ)*T)^ShortModulusScalar.cutoffExponent M<((q*v.1.val:ℕ):ℝ) then term χ b T Δ v else 0

def restriction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool)
    (T Δ : ℝ) (M : ℕ) (v : Index) : ℂ :=
  if ((q*v.1.val:ℕ):ℝ)≤((q:ℝ)*T)^ShortModulusScalar.cutoffExponent M then term χ b T Δ v else 0

/-- The full five-variable original primal series converges absolutely for the new test. -/
theorem summable_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool)
    {T Δ : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) : Summable (fun v => ‖term χ b T Δ v‖) := by
  obtain ⟨C,hC,hb⟩ := exists_term_bound
  exact PositivePowerLattice.summable_norm (by norm_num : (1:ℝ)<3/2) (by norm_num : (1:ℝ)<7/4)
    (term χ b T Δ) (hb χ b T Δ hΔ hDT)

lemma summable_term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool)
    {T Δ : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) : Summable (term χ b T Δ) :=
  (summable_norm χ b hΔ hDT).of_norm

lemma summable_tail_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool)
    {T Δ : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (M : ℕ) : Summable (fun v => ‖tail χ b T Δ M v‖) := by
  have h := (summable_norm χ b hΔ hDT).indicator
    {v : Index | ((q:ℝ)*T)^ShortModulusScalar.cutoffExponent M<((q*v.1.val:ℕ):ℝ)}
  refine h.congr fun v => ?_
  simp only [tail,Set.indicator,Set.mem_ofPred_eq,apply_ite,norm_zero]
  split_ifs <;> rfl

lemma summable_restriction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool)
    {T Δ : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (M : ℕ) : Summable (restriction χ b T Δ M) :=
  (summable_term χ b hΔ hDT).indicator
    {v : Index | ((q*v.1.val:ℕ):ℝ)≤((q:ℝ)*T)^ShortModulusScalar.cutoffExponent M}

lemma decomposition {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool)
    {T Δ : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (M : ℕ) :
    (∑'v,term χ b T Δ v)=(∑'v,restriction χ b T Δ M v)+(∑'v,tail χ b T Δ M v) := by
  rw [←(summable_restriction χ b hΔ hDT M).tsum_add (summable_tail_norm χ b hΔ hDT M).of_norm]
  apply tsum_congr
  intro v
  unfold restriction tail
  by_cases h : ((q*v.1.val:ℕ):ℝ)≤((q:ℝ)*T)^ShortModulusScalar.cutoffExponent M
  · simp only [h,not_lt.mpr h,ite_true,ite_false,add_zero]
  · simp only [h,lt_of_not_ge h,ite_false,ite_true,zero_add]

/-- The quantitative full-series bound includes all reciprocal factors from the original sum. -/
theorem exists_mass_bound : ∃C : ℝ,0<C ∧ ∀{q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)
    (b : Bool)(T Δ : ℝ),1≤Δ → Δ≤T →
    (∑'v,‖term χ b T Δ v‖)≤C*Δ*T^9*(q:ℝ)^6 := by
  obtain ⟨A,hA,ha⟩ := exists_term_bound
  let S : ℝ := ∑'v,weight (3/2) (7/4) v
  have hS : 0≤S := tsum_nonneg (fun v => (weight_pos _ _ _).le)
  refine ⟨A*(S+1),by positivity,?_⟩
  intro q _ χ b T Δ hΔ hDT
  have hT : 0<T := zero_lt_one.trans_le (hΔ.trans hDT)
  have hs := summable_weight (by norm_num : (1:ℝ)<3/2) (by norm_num : (1:ℝ)<7/4)
  calc
    _ ≤ ∑'v,A*Δ*T^9*(q:ℝ)^6*weight (3/2) (7/4) v :=
      (summable_norm χ b hΔ hDT).tsum_le_tsum (ha χ b T Δ hΔ hDT) (hs.mul_left _)
    _ = A*Δ*T^9*(q:ℝ)^6*S := tsum_mul_left
    _ ≤ _ := by dsimp [S] at hS ⊢;nlinarith [show 0≤A*Δ*T^9*(q:ℝ)^6 by positivity]

/-- Explicit L(M)=4M+65 makes the actual c>Q^L tail O(Q^-M), uniformly in every original parameter. -/
theorem exists_tail_bound : ∃C : ℝ,0<C ∧ ∀(M : ℕ){q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)
    (b : Bool)(T Δ : ℝ),1≤Δ → Δ≤T →
    (∑'v,‖tail χ b T Δ M v‖)≤C*((q:ℝ)*T)^(-(M:ℝ)) ∧
    ‖(∑'v,term χ b T Δ v)-(∑'v,restriction χ b T Δ M v)‖≤C*((q:ℝ)*T)^(-(M:ℝ)) := by
  obtain ⟨A,hA,ha⟩ := exists_term_bound
  let S : ℝ := ∑'v,weight (5/4) (7/4) v
  have hS : 0≤S := tsum_nonneg (fun v => (weight_pos _ _ _).le)
  refine ⟨A*(S+1),by positivity,?_⟩
  intro M q _ χ b T Δ hΔ hDT
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hq0 : (0:ℝ)<q := zero_lt_one.trans_le hq
  have hT : 1≤T := hΔ.trans hDT
  have hQ : 1≤(q:ℝ)*T := one_le_mul_of_one_le_of_one_le hq hT
  have hqQ : (q:ℝ)≤(q:ℝ)*T := le_mul_of_one_le_right hq0.le hT
  have hp := ShortModulusScalar.parameter_bound hq hΔ hDT
  have hf (v : Index) : ‖term χ b T Δ v‖≤A*((q:ℝ)*T)^16*weight (3/2) (7/4) v := by
    apply (ha χ b T Δ hΔ hDT v).trans
    calc
      _ = A*(Δ*T^9*(q:ℝ)^6)*weight (3/2) (7/4) v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hA.le) (weight_pos _ _ _).le
  have ht := ShortModulusScalar.norm_literal_tail hA.le hQ hq0 hqQ M (term χ b T Δ) hf
  have hb : (∑'v,‖tail χ b T Δ M v‖)≤(A*S)*((q:ℝ)*T)^(-(M:ℝ)) := by
    simpa only [tail,Nat.cast_mul] using ht.2
  have hb' : (∑'v,‖tail χ b T Δ M v‖)≤A*(S+1)*((q:ℝ)*T)^(-(M:ℝ)) :=
    hb.trans (by gcongr;linarith)
  refine ⟨hb',?_⟩
  rw [decomposition χ b hΔ hDT M,add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm (summable_tail_norm χ b hΔ hDT M)).trans hb'

/-- The paper's stronger admissible range Delta^2≤T is covered without any upper height cutoff. -/
theorem original_range {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool)
    {T Δ : ℝ} (hΔ : 1≤Δ) (hDT : Δ^2≤T) : Summable (fun v => ‖term χ b T Δ v‖) :=
  summable_norm χ b hΔ (by nlinarith)

end DirichletWeylBound.AdmissibleShortModulus
