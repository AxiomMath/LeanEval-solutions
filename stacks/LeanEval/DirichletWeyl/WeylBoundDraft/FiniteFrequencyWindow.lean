module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteDyadicCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrequencyLatticeTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteFrequencyWindow
open Complex Real FrequencyLatticeTail
abbrev Frequency := Fin 3 → ℤ

def nonzero (a : Frequency → ℂ) (m : Frequency) : ℂ :=
  if ∀i,m i≠0 then a m else 0

def zero (a : Frequency → ℂ) (m : Frequency) : ℂ :=
  if ∀i,m i≠0 then 0 else a m

def coordinates (m : Frequency) : Fin 3 → ℝ := fun i => |(m i:ℝ)|

lemma norm_nonzero_le (a : Frequency → ℂ) (m : Frequency) : ‖nonzero a m‖≤‖a m‖ := by
  unfold nonzero
  split_ifs <;> simp

lemma summable_norm_nonzero {a : Frequency → ℂ} (ha : Summable (fun m => ‖a m‖)) :
    Summable (fun m => ‖nonzero a m‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_nonzero_le a) ha

lemma summable_norm_zero {a : Frequency → ℂ} (ha : Summable (fun m => ‖a m‖)) :
    Summable (fun m => ‖zero a m‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ha
  intro m
  unfold zero
  split_ifs <;> simp

lemma decomposition {a : Frequency → ℂ} (ha : Summable (fun m => ‖a m‖)) :
    (∑'m,a m)=(∑'m,zero a m)+(∑'m,nonzero a m) := by
  rw [← (summable_norm_zero ha).of_norm.tsum_add (summable_norm_nonzero ha).of_norm]
  apply tsum_congr
  intro m
  simp only [zero,nonzero]
  split_ifs <;> simp

/-- All finite genuine frequency dyadic windows, with zero modes reserved separately. -/
def dyadic (N : ℕ) (a : Frequency → ℂ) : ℂ :=
  ∑ k : Fin 3 → Fin N,∑'m,((∏i,DyadicPartition.piece (k i).val (coordinates m i):ℝ):ℂ)*nonzero a m

lemma dyadic_eq {a : Frequency → ℂ} (ha : Summable (fun m => ‖a m‖)) (N : ℕ) :
    dyadic N a=∑'m,(FiniteDyadicCutoff.weight N (coordinates m):ℂ)*nonzero a m := by
  apply FiniteDyadicCutoff.sum_tsum_pieces N coordinates (nonzero a) _ (summable_norm_nonzero ha)
  intro m hm i
  have hmi : m i≠0 := by
    by_contra hi
    have he : ¬∀j,m j≠0 := fun h => h i hi
    simp [nonzero,he] at hm
  change (1:ℝ)≤|(m i:ℝ)|
  exact_mod_cast Int.one_le_abs hmi

/-- The smoothed dyadic series is literally a finite lattice sum. -/
theorem dyadic_eq_sum {a : Frequency → ℂ} (ha : Summable (fun m => ‖a m‖)) (N : ℕ) :
    dyadic N a=∑m∈box ((2:ℝ)^N),(FiniteDyadicCutoff.weight N (coordinates m):ℂ)*nonzero a m := by
  rw [dyadic_eq ha]
  apply tsum_eq_sum
  intro m hm
  have hout : ¬∀i,|(m i:ℝ)|≤(2:ℝ)^N := fun hi => hm (mem_box.mpr hi)
  push Not at hout
  obtain ⟨i,hi⟩ := hout
  rw [FiniteDyadicCutoff.weight_eq_zero N (coordinates m) ⟨i,hi.le⟩]
  simp

/-- The omitted nonzero dyadic frequencies are bounded by the actual whole-lattice tail. -/
theorem norm_error_le {a : Frequency → ℂ} (ha : Summable (fun m => ‖a m‖))
    (N : ℕ) {R : ℝ} (hR : 2*R≤(2:ℝ)^N) :
    ‖(∑'m,a m)-((∑'m,zero a m)+dyadic N a)‖≤∑'m,‖tail R a m‖ := by
  rw [decomposition ha,dyadic_eq ha]
  have he : (∑'m,zero a m)+(∑'m,nonzero a m)-
      ((∑'m,zero a m)+(∑'m,(FiniteDyadicCutoff.weight N (coordinates m):ℂ)*nonzero a m))=
      (∑'m,nonzero a m)-(∑'m,(FiniteDyadicCutoff.weight N (coordinates m):ℂ)*nonzero a m) := by ring
  rw [he]
  apply (FiniteDyadicCutoff.norm_error_le N coordinates (nonzero a) (summable_norm_nonzero ha)).trans
  have hb : Summable (fun m => if ∀j,2*coordinates m j≤(2:ℝ)^N then (0:ℝ) else ‖nonzero a m‖) := by
    apply Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) _ (summable_norm_nonzero ha)
    intro m
    split_ifs <;> simp
  apply hb.tsum_le_tsum _ (summable_norm_tail ha R)
  intro m
  split_ifs with hm
  · exact norm_nonneg _
  · have hout : m∉box R := by
      intro hin
      apply hm
      intro j
      exact (mul_le_mul_of_nonneg_left (mem_box.mp hin j) (by norm_num)).trans hR
    simpa [tail,hout] using norm_nonzero_le a m

end DirichletWeylBound.FiniteFrequencyWindow
