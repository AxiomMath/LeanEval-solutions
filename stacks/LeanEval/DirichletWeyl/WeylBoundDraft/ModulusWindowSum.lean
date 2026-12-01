module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicPartition
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.PNat.Interval

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ModulusWindowSum
open Complex

/-- Literal finite list of modulus dyadic windows over positive modulus multipliers. -/
def value (q : ℕ) (N : ℕ) (F : ℕ+ → ℂ) : ℂ :=
  ∑h∈Finset.range N,∑'r : ℕ+,(DyadicPartition.piece h ((q:ℝ)*(r:ℝ)):ℂ)*F r

def bound (N : ℕ) : ℕ+ := ⟨2^N,pow_pos (by norm_num) N⟩

lemma modulus_le {q N h : ℕ} {r : ℕ+} (hh : h<N)
    (hw : DyadicPartition.piece h ((q:ℝ)*(r:ℝ))≠0) :
    (q:ℝ)*(r:ℝ)≤(2:ℝ)^N := by
  have hupper := (DyadicPartition.piece_support h _ hw).2
  have hp : (2:ℝ)^(h+1)≤(2:ℝ)^N := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at hp
  linarith

lemma series_eq {q : ℕ} (hq : 1≤q) (N : ℕ) {h : ℕ} (hh : h<N) (F : ℕ+ → ℂ) :
    (∑'r : ℕ+,(DyadicPartition.piece h ((q:ℝ)*(r:ℝ)):ℂ)*F r)=
      ∑r∈Finset.Iic (bound N),(DyadicPartition.piece h ((q:ℝ)*(r:ℝ)):ℂ)*F r := by
  apply tsum_eq_sum
  intro r hr
  have hz : DyadicPartition.piece h ((q:ℝ)*(r:ℝ))=0 := by
    by_contra hz
    have hc := modulus_le hh hz
    have hq' : (1:ℝ)≤q := by exact_mod_cast hq
    have hr' : (0:ℝ)≤r := by positivity
    have hb : (r:ℝ)≤(2:ℝ)^N := (le_mul_of_one_le_left hr' hq').trans hc
    have hn : r≤bound N := by
      change r.val≤2^N
      exact_mod_cast hb
    exact hr (Finset.mem_Iic.mpr hn)
  simp only [hz,Complex.ofReal_zero,zero_mul]

lemma value_eq {q : ℕ} (hq : 1≤q) (N : ℕ) (F : ℕ+ → ℂ) :
    value q N F=∑h∈Finset.range N,∑r∈Finset.Iic (bound N),
      (DyadicPartition.piece h ((q:ℝ)*(r:ℝ)):ℂ)*F r := by
  apply Finset.sum_congr rfl
  intro h hh
  exact series_eq hq N (Finset.mem_range.mp hh) F

/-- A uniform per-modulus error inside the true support survives all actual window summation. -/
theorem norm_error_le {q : ℕ} (hq : 1≤q) (N : ℕ) (F G : ℕ+ → ℂ)
    {E : ℝ} (hE : 0≤E) (hb : ∀r : ℕ+,(q:ℝ)*(r:ℝ)≤(2:ℝ)^N → ‖F r-G r‖≤E) :
    ‖value q N F-value q N G‖≤(N:ℝ)*(2:ℝ)^N*E := by
  rw [value_eq hq N F,value_eq hq N G,← Finset.sum_sub_distrib]
  have hlocal (h : ℕ) (hh : h∈Finset.range N) (r : ℕ+) :
      ‖(DyadicPartition.piece h ((q:ℝ)*(r:ℝ)):ℂ)*F r-
        (DyadicPartition.piece h ((q:ℝ)*(r:ℝ)):ℂ)*G r‖≤E := by
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (DyadicPartition.piece_nonneg _ _)]
    by_cases hw : DyadicPartition.piece h ((q:ℝ)*(r:ℝ))=0
    · simpa only [hw,zero_mul] using hE
    · exact (mul_le_of_le_one_left (norm_nonneg _) (DyadicPartition.window_le_one _)).trans
        (hb r (modulus_le (Finset.mem_range.mp hh) hw))
  calc
    _ ≤ ∑h∈Finset.range N,‖(∑r∈Finset.Iic (bound N),(DyadicPartition.piece h ((q:ℝ)*(r:ℝ)):ℂ)*F r)-
        (∑r∈Finset.Iic (bound N),(DyadicPartition.piece h ((q:ℝ)*(r:ℝ)):ℂ)*G r)‖ := norm_sum_le _ _
    _ ≤ ∑h∈Finset.range N,∑r∈Finset.Iic (bound N),E := by
      apply Finset.sum_le_sum
      intro h hh
      rw [← Finset.sum_sub_distrib]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => hlocal h hh r))
    _ = _ := by
      have hcard : (Finset.Iic (bound N)).card=2^N := by
        rw [Finset.Iic_eq_Icc,PNat.card_Icc,PNat.bot_eq_one]
        simp [bound]
      simp only [Finset.sum_const,Finset.card_range,hcard,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      ring

lemma count_le (N : ℕ) : (N:ℝ)≤(2:ℝ)^N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    have h1 : (1:ℝ)≤(2:ℝ)^N := one_le_pow₀ (by norm_num)
    linarith

/-- A polynomial cutoff incurs only a fixed polynomial counting loss. -/
theorem norm_error_polynomial {q : ℕ} (hq : 1≤q) (N L : ℕ)
    (hcap : (2:ℝ)^N≤(q:ℝ)^L) (F G : ℕ+ → ℂ)
    {E : ℝ} (hE : 0≤E) (hb : ∀r : ℕ+,(q:ℝ)*(r:ℝ)≤(q:ℝ)^L → ‖F r-G r‖≤E) :
    ‖value q N F-value q N G‖≤(q:ℝ)^(2*L)*E := by
  apply (norm_error_le hq N F G hE (fun r hr => hb r (hr.trans hcap))).trans
  calc
    _ ≤ ((q:ℝ)^L*(q:ℝ)^L)*E := by
      apply mul_le_mul_of_nonneg_right _ hE
      exact mul_le_mul ((count_le N).trans hcap) hcap (by positivity) (by positivity)
    _ = _ := by rw [← pow_add];congr 2;omega

end DirichletWeylBound.ModulusWindowSum
