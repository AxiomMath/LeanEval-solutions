module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearFrequencyPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhNearOriginalRadius

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhOriginalRadiusPhysical
open Complex Real MeasureTheory AdmissibleShortSinhPhysical NormalizedMinusEstimate DyadicPoisson DyadicRescale

/-- Arbitrary true nearzero-frequency decay after the original arithmetic coefficient,
spatial Jacobian and middle-band normalization. The original R may range up to T. -/
theorem exists_bound (N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (T Δ d R L : ℝ)
      (n : DyadicSeries.Scale) (m : Fin 3→ℤ),
      1≤Δ → Δ≤T → 0<d → 0<R → 0<L →
      T/(64*Real.pi)≤argumentScale n ((q*r:ℕ):ℝ) → R≤T →
      (∃i,L≤|(m i:ℝ)*scales n i/((q*r:ℕ):ℝ)|) → (8*Real.cosh (128*Real.pi))*R≤L →
      ‖termPiece (r:=r) χ T Δ d R n m 0‖≤C*Δ*R/L^N*Real.sqrt (volumeScale n) := by
  obtain ⟨A,hA,ha⟩ := AdmissibleShortSinhNearFrequency.exists_bound N
  refine ⟨A*(64*Real.pi),by positivity,?_⟩
  intro q r iq ir χ T Δ d R L n m hΔ hDT hd hR hL hTX hRT hfreq hRL
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hc : (0:ℝ)<(q*r:ℕ) := by exact_mod_cast NeZero.pos (q*r)
  have hY₁ : 0<firstScale q n := div_pos (scales_pos n 0) hq
  have hY₂ : 0<secondScale q d n := by
    unfold secondScale
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (scales_pos n 1)) (scales_pos n 2)) (sq_pos_of_pos hq)
  have hV : 0<Real.sqrt (volumeScale n) := Real.sqrt_pos.mpr (volumeScale_pos n)
  have hX : 0<argumentScale n ((q*r:ℕ):ℝ) := div_pos hV hc
  obtain ⟨i,hi⟩ := hfreq
  have hsum : L≤∑j : Fin 3,|(m j:ℝ)*scales n j/((q*r:ℕ):ℝ)| :=
    hi.trans (Finset.single_le_sum (f:=fun j : Fin 3=>|(m j:ℝ)*scales n j/((q*r:ℕ):ℝ)|) (fun j _=>abs_nonneg _) (Finset.mem_univ i))
  have h := ha χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n ((q*r:ℕ):ℝ)) R L
    (fun i=>(m i:ℝ)*scales n i/((q*r:ℕ):ℝ)) hΔ hDT hY₁ hY₂ hX hR hL hsum
    ⟨i,(SinhNearOriginalRadius.threshold_bound hX hR hTX hRT).trans (hRL.trans hi)⟩
  apply (norm_termPiece_le χ T Δ d R n m 0).trans
  simp only [fourierPiece,unitPiece,Matrix.cons_val_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hV]
  apply (mul_le_mul_of_nonneg_left h hV.le).trans
  have hT : T≤argumentScale n ((q*r:ℕ):ℝ)*(64*Real.pi) :=
    (div_le_iff₀ (by positivity : 0<64*Real.pi)).mp hTX
  have hratio : T/argumentScale n ((q*r:ℕ):ℝ)≤64*Real.pi := (div_le_iff₀ hX).mpr (by nlinarith [hT])
  calc
    _ = (A*Δ*R/L^N*Real.sqrt (volumeScale n))*(T/argumentScale n ((q*r:ℕ):ℝ)) := by ring
    _ ≤ (A*Δ*R/L^N*Real.sqrt (volumeScale n))*(64*Real.pi) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring
end DirichletWeylBound.AdmissibleShortSinhOriginalRadiusPhysical
