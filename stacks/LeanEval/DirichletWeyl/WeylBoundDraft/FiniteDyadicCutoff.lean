module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicPartition
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteDyadicCutoff
open Complex Real

/-- The exact finite dyadic weight on positive coordinates. -/
def weight {d : ℕ} (N : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i, DyadicPartition.cutoff (2*x i/(2:ℝ)^N)

theorem weight_nonneg {d : ℕ} (N : ℕ) (x : Fin d → ℝ) : 0≤weight N x := by
  apply Finset.prod_nonneg
  intro i _
  exact Real.smoothTransition.nonneg _

theorem weight_le_one {d : ℕ} (N : ℕ) (x : Fin d → ℝ) : weight N x≤1 := by
  apply Finset.prod_le_one₀
  · intro i _;exact Real.smoothTransition.nonneg _
  · intro i _;exact Real.smoothTransition.le_one _

/-- This is a finite product of actual partition windows, rather than a new cutoff assumption. -/
theorem sum_pieces {d : ℕ} (N : ℕ) (x : Fin d → ℝ) (hx : ∀i,1≤x i) :
    (∑ k : Fin d → Fin N, ∏ i, DyadicPartition.piece (k i).val (x i))=weight N x := by
  rw [← Fintype.prod_sum (fun (i : Fin d) (j : Fin N) => DyadicPartition.piece j.val (x i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.sum_univ_eq_sum_range (fun j => DyadicPartition.piece j (x i)), DyadicPartition.sum_range_piece,
    DyadicPartition.cutoff_zero (x := 2*x i) (by linarith [hx i]),sub_zero]

theorem weight_eq_one {d : ℕ} (N : ℕ) (x : Fin d → ℝ) (hx : ∀i,2*x i≤(2:ℝ)^N) :
    weight N x=1 := by
  apply Finset.prod_eq_one
  intro i _
  exact DyadicPartition.cutoff_one ((div_le_one (by positivity : (0:ℝ)<2^N)).mpr (hx i))

theorem weight_eq_zero {d : ℕ} (N : ℕ) (x : Fin d → ℝ) (hx : ∃i,(2:ℝ)^N≤x i) :
    weight N x=0 := by
  obtain ⟨i,hi⟩ := hx
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact DyadicPartition.cutoff_zero ((le_div_iff₀ (by positivity : (0:ℝ)<2^N)).mpr (by linarith))

/-- A product of the original dyadic pieces is bounded by one. -/
theorem pieces_nonneg {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) :
    0≤∏i,DyadicPartition.piece (k i) (x i) :=
  Finset.prod_nonneg (fun _ _ => DyadicPartition.window_nonneg _)

theorem pieces_le_one {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) :
    (∏i,DyadicPartition.piece (k i) (x i))≤1 := by
  apply Finset.prod_le_one₀
  · intro i _;exact DyadicPartition.window_nonneg _
  · intro i _;exact DyadicPartition.window_le_one _

theorem summable_pieces {ι : Type*} {d : ℕ} (k : Fin d → ℕ)
    (x : ι → Fin d → ℝ) (a : ι → ℂ) (ha : Summable (fun i => ‖a i‖)) :
    Summable (fun i => ((∏j,DyadicPartition.piece (k j) (x i j):ℝ):ℂ)*a i) := by
  apply ha.of_norm_bounded
  intro i
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pieces_nonneg _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pieces_le_one _ _)

/-- Finite dyadic summation commutes with the actual absolutely convergent series. -/
theorem sum_tsum_pieces {ι : Type*} {d : ℕ} (N : ℕ) (x : ι → Fin d → ℝ)
    (a : ι → ℂ) (hx : ∀i,a i≠0 → ∀j,1≤x i j) (ha : Summable (fun i => ‖a i‖)) :
    (∑ k : Fin d → Fin N, ∑'i,((∏j,DyadicPartition.piece (k j).val (x i j):ℝ):ℂ)*a i)=
      ∑'i,(weight N (x i):ℂ)*a i := by
  let f : (Fin d → Fin N) → ι → ℂ := fun k i =>
    ((∏j,DyadicPartition.piece (k j).val (x i j):ℝ):ℂ)*a i
  have hf (k : Fin d → Fin N) : Summable (f k) :=
    summable_pieces (fun j => (k j).val) x a ha
  calc
    _ = ∑'i,∑ k : Fin d → Fin N,f k i :=
      (Summable.tsum_finsetSum (s := Finset.univ) (f := f) (fun k _ => hf k)).symm
    _ = _ := by
      apply tsum_congr
      intro i
      dsimp [f]
      by_cases hi : a i=0
      · simp [hi]
      · rw [← Finset.sum_mul,← Complex.ofReal_sum,sum_pieces N (x i) (hx i hi)]

/-- Exact finite dyadic truncation is controlled by the true absolute tail outside its plateau. -/
theorem norm_error_le {ι : Type*} {d : ℕ} (N : ℕ) (x : ι → Fin d → ℝ) (a : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖)) :
    ‖(∑'i,a i)-(∑'i,(weight N (x i):ℂ)*a i)‖≤
      ∑'i,if ∀j,2*x i j≤(2:ℝ)^N then 0 else ‖a i‖ := by
  classical
  let b : ι → ℝ := fun i => if ∀j,2*x i j≤(2:ℝ)^N then 0 else ‖a i‖
  have hb : Summable b := Summable.of_nonneg_of_le (fun i => by dsimp [b];split_ifs <;> positivity)
    (fun i => by dsimp [b];split_ifs <;> simp) ha
  have hw : Summable (fun i => (weight N (x i):ℂ)*a i) := ha.of_norm_bounded (fun i => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one _ _))
  have hpoint (i : ι) : ‖a i-(weight N (x i):ℂ)*a i‖≤b i := by
    dsimp [b]
    split_ifs with hi
    · rw [weight_eq_one N (x i) hi];simp
    · rw [show a i-(weight N (x i):ℂ)*a i=((1-weight N (x i):ℝ):ℂ)*a i by push_cast;ring,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (weight_le_one _ _))]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [weight_nonneg N (x i)])
  have hs : Summable (fun i => ‖a i-(weight N (x i):ℂ)*a i‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hpoint hb
  rw [← ha.of_norm.tsum_sub hw]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hpoint hb)

end DirichletWeylBound.FiniteDyadicCutoff
