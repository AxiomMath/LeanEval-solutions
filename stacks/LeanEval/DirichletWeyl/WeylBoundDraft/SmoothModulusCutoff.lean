module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualInfiniteModulus
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteDyadicCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SmoothModulusCutoff
open Complex PositivePowerLattice UncutModulusDecay

/-- Actual modulus windows, with the full uncut original d/primal series retained. -/
def value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (N : ℕ) : ℂ :=
  ∑h∈Finset.range N,∑'v : Index,
    (DyadicPartition.piece h ((q:ℝ)*(v.1:ℝ)):ℂ)*(term χ T false v+term χ T true v)

lemma summable_norm_pair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 1≤T) : Summable (fun v : Index => ‖term χ T false v+term χ T true v‖) :=
  (ActualInfiniteModulus.summable_mass χ hT).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)

lemma value_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 1≤T) (N : ℕ) :
    value χ T N=∑'v : Index,(FiniteDyadicCutoff.weight N (fun _ : Fin 1 => (q:ℝ)*(v.1:ℝ)):ℂ)*
      (term χ T false v+term χ T true v) := by
  have hs := summable_norm_pair χ hT
  let f : ℕ → Index → ℂ := fun h v => (DyadicPartition.piece h ((q:ℝ)*(v.1:ℝ)):ℂ)*
    (term χ T false v+term χ T true v)
  have hf (h : ℕ) : Summable (f h) := by
    apply hs.of_norm_bounded
    intro v
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (DyadicPartition.piece_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (DyadicPartition.window_le_one _)
  unfold value
  change (∑h∈Finset.range N,∑'v,f h v)=_
  rw [← Summable.tsum_finsetSum (fun h _ => hf h)]
  apply tsum_congr
  intro v
  dsimp [f]
  rw [← Finset.sum_mul,← Complex.ofReal_sum,DyadicPartition.sum_range_piece]
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hr : (1:ℝ)≤v.1 := by exact_mod_cast v.1.property
  rw [DyadicPartition.cutoff_zero (by nlinarith : (2:ℝ)≤2*((q:ℝ)*(v.1:ℝ))),sub_zero]
  simp only [FiniteDyadicCutoff.weight,Fin.prod_univ_one]

/-- Absolute original modulus tails control the genuine smooth window error. -/
theorem norm_error_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hT : 1≤T) (N : ℕ) (R : ℝ) (hRN : 2*(q:ℝ)*R≤(2:ℝ)^N) :
    ‖ActualInfiniteModulus.value χ T-value χ T N‖≤
      (∑'v : Index,‖tail R (term χ T false) v‖)+
      (∑'v : Index,‖tail R (term χ T true) v‖) := by
  have hs := ActualInfiniteModulus.summable_mass χ hT
  have ht (b : Bool) : Summable (fun v : Index => ‖tail R (term χ T b) v‖) := by
    apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro v
    unfold tail
    split_ifs
    · cases b <;> nlinarith [norm_nonneg (term χ T false v),norm_nonneg (term χ T true v)]
    · simp only [norm_zero]
      positivity
  have hm := (ht false).add (ht true)
  have he := FiniteDyadicCutoff.norm_error_le N (fun v : Index => fun _ : Fin 1 => (q:ℝ)*(v.1:ℝ))
    (fun v => term χ T false v+term χ T true v) (summable_norm_pair χ hT)
  rw [value_eq χ hT]
  apply he.trans
  rw [← (ht false).tsum_add (ht true)]
  have hleft : Summable (fun v : Index => if ∀j : Fin 1,2*((q:ℝ)*(v.1:ℝ))≤(2:ℝ)^N then (0:ℝ) else ‖term χ T false v+term χ T true v‖) := by
    apply (summable_norm_pair χ hT).of_nonneg_of_le
    · intro v;split_ifs <;> positivity
    · intro v;split_ifs <;> simp
  apply hleft.tsum_le_tsum _ hm
  intro v
  split_ifs with hv
  · positivity
  · have hr : R<(v.1:ℝ) := by
      by_contra h
      apply hv
      intro j
      have hq : (0:ℝ)≤q := by positivity
      nlinarith [not_lt.mp h]
    simp only [tail,ite_eq_left hr]
    exact norm_add_le _ _

/-- A finite list of actual modulus dyadic windows approximates the entire original series. -/
theorem exists_approximation (B : ℝ) : ∃M : ℕ,∃K : ℝ,0<K ∧
    ∀q : ℕ,2≤q → ∃N : ℕ,(2:ℝ)^N≤(q:ℝ)^((M+3:ℕ):ℝ) ∧
    ∀[NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),1≤T → T≤q →
      ‖ActualInfiniteModulus.value χ T-value χ T N‖≤K*(q:ℝ)^(-B) := by
  obtain ⟨M,K,hK,hb⟩ := ActualInfiniteModulus.exists_cutoff B
  refine ⟨M,2*K,by positivity,?_⟩
  intro q hq
  obtain ⟨N,hN,hcap⟩ := NaturalModulusPowers.dyadic_cutoff hq (M+1)
  refine ⟨N,by simpa [Nat.add_assoc] using hcap,?_⟩
  intro _ χ T hT hTq
  have hRN : 2*(q:ℝ)*(q:ℝ)^M≤(2:ℝ)^N := by
    simpa only [Real.rpow_natCast,pow_succ,mul_comm,mul_left_comm,mul_assoc] using hN
  have h := norm_error_le χ hT N ((q:ℝ)^M) hRN
  have hp := ((hb χ T hT hTq).1 false).2
  have hm := ((hb χ T hT hTq).1 true).2
  nlinarith

end DirichletWeylBound.SmoothModulusCutoff
