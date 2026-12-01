module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ModulusWindowSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalSignApproximation
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualNaturalWindow

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalSignNatural
open Complex PositivePowerLattice OriginalSignSeries

/-- The actual joint series regroups as the same original per-modulus series. -/
theorem original_windows_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 1≤T) (b : Bool) (N : ℕ) :
    window χ T b N=ModulusWindowSum.value q N (original χ T b) := by
  apply Finset.sum_congr rfl
  intro h hh
  have hs := OriginalSignApproximation.summable_norm χ hT b
  have hw : Summable (fun v : Index => (DyadicPartition.piece h ((q:ℝ)*(v.1:ℝ)):ℂ)*
      (UncutModulusDecay.term χ T b v)) := by
    apply hs.of_norm_bounded
    intro v
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (DyadicPartition.piece_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (DyadicPartition.window_le_one _)
  rw [hw.tsum_prod]
  apply tsum_congr
  intro r
  let : NeZero r.val := ⟨r.ne_zero⟩
  change (∑'v : PrimalPositiveLattice.Index,(DyadicPartition.piece h ((q:ℝ)*(r:ℝ)):ℂ)*
      (UncutPrimalTerms.term (r:=r.val) χ T b v))=_
  rw [tsum_mul_left]
  rfl

/-- The true rejected natural ranges have arbitrary saving after all actual finite modulus windows. -/
theorem exists_error (L : ℕ) {η : ℝ} (hη : 0<η) (B : ℝ) : ∃K : ℝ,0<K ∧
    ∀{q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),2≤q → 1≤T → T≤q → ∀b : Bool,
      ∀N : ℕ,(2:ℝ)^N≤(q:ℝ)^L →
      ‖window χ T b N-ModulusWindowSum.value q N (kept χ T η b)‖≤K*(q:ℝ)^(-B) := by
  obtain ⟨K,hK,hb⟩ := ActualNaturalWindow.exists_truncation L hη (B+2*L)
  refine ⟨K,hK,?_⟩
  intro q _ χ T hq hT hTq b N hcap
  have hq0 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  rw [original_windows_eq χ hT b N]
  have herror (r : ℕ+) (hr : (q:ℝ)*(r:ℝ)≤(q:ℝ)^L) :
      ‖original χ T b r-kept χ T η b r‖≤K*(q:ℝ)^(-(B+2*L)) := by
    let : NeZero r.val := ⟨r.ne_zero⟩
    have h := hb q r.val χ T hq hT hTq (by simpa only [Nat.cast_mul] using hr)
    change ‖(∑'v,UncutPrimalTerms.term (r:=r.val) χ T b v)-
      (∑'w,NaturalDyadicSeries.kept q T η (UncutPrimalTerms.term (r:=r.val) χ T b) w)‖≤_
    rw [(h.1 b).2.2.2.2]
    apply (norm_tsum_le_tsum_norm (h.1 b).2.2.2.1).trans
    apply le_trans _ h.2.2.1
    apply ((h.1 b).2.2.2.1).tsum_le_tsum _ h.2.1
    intro w
    cases b <;> nlinarith [norm_nonneg (NaturalDyadicSeries.rejected q T η (UncutPrimalTerms.term (r:=r.val) χ T false) w),norm_nonneg (NaturalDyadicSeries.rejected q T η (UncutPrimalTerms.term (r:=r.val) χ T true) w)]
  have he := ModulusWindowSum.norm_error_polynomial (show 1≤q by omega) N L hcap
    (original χ T b) (kept χ T η b) (by positivity : 0≤K*(q:ℝ)^(-(B+2*L))) herror
  apply he.trans_eq
  calc
    _ = K*((q:ℝ)^((2*L:ℕ):ℝ)*(q:ℝ)^(-(B+2*L))) := by rw [Real.rpow_natCast];ring
    _ = _ := by rw [← Real.rpow_add hq0];congr 2;push_cast;ring

end DirichletWeylBound.OriginalSignNatural
