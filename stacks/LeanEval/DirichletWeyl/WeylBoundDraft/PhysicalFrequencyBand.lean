module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalModulusWindow
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryRemainderRange
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteFrequencyWindow

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalFrequencyBand
open Complex Real HOctantPoisson

/-- Genuine four positive indices, reordered with the modulus first. -/
def indexEquiv : (ℕ+ × PositiveFrequency) ≃ GlobalHSeries.Index where
  toFun z := ((z.2 0,z.2 1),(z.2 2,z.1))
  invFun w := (w.2.2,HActualMellin.frequency w)
  left_inv z := by
    apply Prod.ext
    · rfl
    · ext i;fin_cases i <;> rfl
  right_inv w := rfl

lemma cutoff_eq {q : ℕ} [NeZero q] (k : Fin 3 → ℕ) (C : ℝ) (r : ℕ+) (m : PositiveFrequency) :
    StationaryRemainderRange.cutoff q (fun i => (2:ℝ)^(k i)) C (indexEquiv (r,m))=
      DyadicPartition.window (((q*r.val:ℕ):ℝ)/C)*∏i,DyadicPartition.piece (k i) (m i:ℝ) := by
  have hq : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  change (∏i : Fin 4,DyadicPartition.window
    ((HSeriesMellin.point ((m 0,m 1),(m 2,r))) i/RescaledFourierProfile.physicalScales q (fun i => (2:ℝ)^(k i)) C i))=_
  rw [Fin.prod_univ_four,Fin.prod_univ_three]
  change DyadicPartition.window ((m 0:ℝ)/(2:ℝ)^(k 0))*
    DyadicPartition.window ((m 1:ℝ)/(2:ℝ)^(k 1))*
    DyadicPartition.window ((m 2:ℝ)/(2:ℝ)^(k 2))*DyadicPartition.window ((r:ℝ)/(C/q))=_
  have he : (r:ℝ)/(C/(q:ℝ))=((q*r.val:ℕ):ℝ)/C := by push_cast;field_simp
  rw [he]
  unfold DyadicPartition.piece
  ring

lemma coordinates_octant (e : Signs) (m : PositiveFrequency) :
    FiniteFrequencyWindow.coordinates (octant e m)=fun i => (m i:ℝ) := by
  funext i
  change |((signed (e i) (m i)):ℝ)|=(m i:ℝ)
  cases e i <;> simp [signed]

/-- Compact support removes exactly the original four-coordinate band. -/
lemma band_sum_eq {q : ℕ} [NeZero q] (k : Fin 3 → ℕ) {C : ℝ} (hC : 0<C)
    (a : ℕ+ → Frequency → ℂ) (e : Signs) :
    (∑w∈StationaryRemainderRange.band q (fun i => (2:ℝ)^(k i)) C,
      (StationaryRemainderRange.cutoff q (fun i => (2:ℝ)^(k i)) C w:ℂ)*
        a w.2.2 (octant e (HActualMellin.frequency w)))=
      ∑r∈ZeroDyadicAssembly.moduli q C,PhysicalModulusWindow.extend (fun r =>
        (DyadicPartition.window (((q*r.val:ℕ):ℝ)/C):ℂ)*
          ∑'m : PositiveFrequency,((∏i,DyadicPartition.piece (k i) (m i:ℝ):ℝ):ℂ)*a r (octant e m)) r := by
  let f : GlobalHSeries.Index → ℂ := fun w =>
    (StationaryRemainderRange.cutoff q (fun i => (2:ℝ)^(k i)) C w:ℂ)*
      a w.2.2 (octant e (HActualMellin.frequency w))
  have hz (w : GlobalHSeries.Index) (hw : w∉StationaryRemainderRange.band q (fun i => (2:ℝ)^(k i)) C) : f w=0 := by
    have hc : StationaryRemainderRange.cutoff q (fun i => (2:ℝ)^(k i)) C w=0 := by
      by_contra hh
      exact hw (StationaryRemainderRange.cutoff_mem_band (fun _ => by positivity) hC w hh)
    simp [f,hc]
  have hs : Summable f := summable_of_ne_finset_zero hz
  have hp : Summable (fun z => f (indexEquiv z)) := indexEquiv.summable_iff.mpr hs
  rw [PhysicalModulusWindow.sum_eq_tsum hC]
  calc
    _ = ∑'w,f w := (tsum_eq_sum hz).symm
    _ = ∑'z : ℕ+ × PositiveFrequency,f (indexEquiv z) := (indexEquiv.tsum_eq f).symm
    _ = ∑'r : ℕ+,∑'m : PositiveFrequency,f (indexEquiv (r,m)) := hp.tsum_prod' hp.prod_factor
    _ = _ := by
      apply tsum_congr
      intro r
      rw [← tsum_mul_left]
      apply tsum_congr
      intro m
      dsimp [f]
      rw [cutoff_eq,Complex.ofReal_mul]
      have hf : HActualMellin.frequency (indexEquiv (r,m))=m := by ext i;fin_cases i <;> rfl
      rw [hf,mul_assoc]
      rfl

lemma octant_pieces {a : Frequency → ℂ} (ha : Summable (fun m => ‖a m‖)) (k : Fin 3 → ℕ) :
    (∑e : Signs,∑'n : PositiveFrequency,((∏i,DyadicPartition.piece (k i) (n i:ℝ):ℝ):ℂ)*a (octant e n))=
      ∑'m,((∏i,DyadicPartition.piece (k i) (FiniteFrequencyWindow.coordinates m i):ℝ):ℂ)*
        FiniteFrequencyWindow.nonzero a m := by
  let f : Frequency → ℂ := fun m =>
    ((∏i,DyadicPartition.piece (k i) (FiniteFrequencyWindow.coordinates m i):ℝ):ℂ)*a m
  have hf : Summable f := FiniteDyadicCutoff.summable_pieces k FiniteFrequencyWindow.coordinates a ha
  have he := HOctantPoisson.tsum_nonzero hf
  calc
    _ = ∑e : Signs,∑'n : PositiveFrequency,f (octant e n) := by simp only [f,coordinates_octant]
    _ = ∑'m : {m : Frequency // ∀i,m i≠0},f m.val := he.symm
    _ = ∑'m : Frequency,({m : Frequency | ∀i,m i≠0}:Set Frequency).indicator f m :=
      tsum_subtype {m : Frequency | ∀i,m i≠0} f
    _ = _ := tsum_congr (fun m => by
      simp only [Set.indicator,Set.mem_ofPred_eq,FiniteFrequencyWindow.nonzero,f]
      split_ifs <;> simp)

/-- Finite physical band and eight signs equal the literal nonzero frequency window. -/
theorem signed_band_sum {q : ℕ} [NeZero q] (k : Fin 3 → ℕ) {C : ℝ} (hC : 0<C)
    (a : ℕ+ → Frequency → ℂ) (ha : ∀r,Summable (fun m => ‖a r m‖)) :
    (∑e : Signs,∑w∈StationaryRemainderRange.band q (fun i => (2:ℝ)^(k i)) C,
      (StationaryRemainderRange.cutoff q (fun i => (2:ℝ)^(k i)) C w:ℂ)*
        a w.2.2 (octant e (HActualMellin.frequency w)))=
      ∑r∈ZeroDyadicAssembly.moduli q C,PhysicalModulusWindow.extend (fun r =>
        (DyadicPartition.window (((q*r.val:ℕ):ℝ)/C):ℂ)*
          ∑'m,((∏i,DyadicPartition.piece (k i) (FiniteFrequencyWindow.coordinates m i):ℝ):ℂ)*
            FiniteFrequencyWindow.nonzero (a r) m) r := by
  simp_rw [band_sum_eq k hC a]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r=0
  · simp [PhysicalModulusWindow.extend,hr]
  · simp only [PhysicalModulusWindow.extend,dite_eq_right hr,← Finset.mul_sum]
    rw [octant_pieces (ha ⟨r,Nat.pos_of_ne_zero hr⟩)]

end DirichletWeylBound.PhysicalFrequencyBand
