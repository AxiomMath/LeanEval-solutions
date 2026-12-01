module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortUniformSeminorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryLattice

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortUniformLattice
open Complex MeasureTheory Set CoupledPoissonWeight
open DyadicPoisson DyadicRescale NormalizedMinusEstimate ShortUniformScales AdmissibleShortUniformRescale
open MultidimensionalPoisson
open scoped ContDiff FourierTransform

lemma fourier_scale {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ)
    (n : DyadicSeries.Scale) (b : Bool) (ξ : Space) :
    𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n b) ξ = (Real.sqrt (volumeScale n) : ℂ)*
      𝓕 (AdmissibleShortUniformIntegral.unit χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c) b) (scale n ξ) := by
  rw [DyadicFourierRescale.fourier_scale n]
  simp_rw [weight_scale]
  rw [show (fun u => (Real.sqrt (volumeScale n) : ℂ)⁻¹ *
      AdmissibleShortUniformIntegral.unit χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c) b u) =
      fun u => (Real.sqrt (volumeScale n) : ℂ)⁻¹ •
      AdmissibleShortUniformIntegral.unit χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c) b u by rfl,
    DyadicFourierRescale.fourier_const_smul]
  simp only [smul_eq_mul]
  have hs : (volumeScale n : ℂ) = (Real.sqrt (volumeScale n) : ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (volumeScale_pos n).le).symm
  have hn : (Real.sqrt (volumeScale n) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (volumeScale_pos n)).ne'
  rw [hs]
  field_simp

lemma coordinate_decay {c : ℝ} (hc : 1 ≤ c) (n : DyadicSeries.Scale)
    (m : Fin 3 → ℤ) (i : Fin 3) :
    (1+|(scale n (latticePoint 3 c⁻¹ m)) i|)^(-4:ℝ) ≤ c^4/(1+|(m i:ℝ)|)^4 := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hi := scales_one n i
  have hs := (scales_pos n i).le
  have hm := abs_nonneg (m i:ℝ)
  have hbase : 0 < 1+|(m i:ℝ)| := by positivity
  have hl : (1+|(m i:ℝ)|)/c ≤ 1+|(scale n (latticePoint 3 c⁻¹ m)) i| := by
    simp only [scale_apply,latticePoint_apply,abs_mul,abs_inv,abs_of_pos hc0,abs_of_pos (scales_pos n i)]
    apply (div_le_iff₀ hc0).mpr
    field_simp
    nlinarith
  calc
    _ ≤ ((1+|(m i:ℝ)|)/c)^(-4:ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) hl (by norm_num)
    _ = _ := by rw [Real.rpow_neg (by positivity),show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,div_pow,inv_div]

lemma lattice_decay {c : ℝ} (hc : 1 ≤ c) (n : DyadicSeries.Scale) (m : Fin 3 → ℤ) :
    (1+‖scale n (latticePoint 3 c⁻¹ m)‖)^(-12:ℝ) ≤ c^12*(OffstationaryLattice.weight m)^2 := by
  have hh := RescaledMinusFourier.joint_decay_le_product (scale n (latticePoint 3 c⁻¹ m))
    (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<4)
  norm_num only [div_one,mul_neg,neg_mul,show (3:ℝ)*4=12 by norm_num] at hh
  apply hh.trans
  calc
    _ ≤ ∏ i : Fin 3, c^4/(1+|(m i:ℝ)|)^4 := by
      apply Finset.prod_le_prod₀
      · intro i _; positivity
      · intro i _; exact coordinate_decay hc n m i
    _ = _ := by
      simp only [OffstationaryLattice.weight,Fin.prod_univ_three,div_eq_mul_inv,← inv_pow]
      ring

/-- Product lattice decay uniform in every original parameter, for both signs. -/
lemma explicit_lattice_bound (L : ℝ) (hL : 0 ≤ L) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ) (n : DyadicSeries.Scale),
      1 ≤ T → 1 ≤ Δ → Δ^2 ≤ T → 0 < d → 1 ≤ c → c ≤ ((q:ℝ)*T)^L →
      (∀ i, scales n i ≤ ((q:ℝ)*T)^L) → ∀ (b : Bool) (m : Fin 3 → ℤ),
        ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n b) (latticePoint 3 c⁻¹ m)‖ ≤
          C*((q:ℝ)*T)^(90*L+15)*(OffstationaryLattice.weight m)^2 := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortUniformFourier.decay_bound 12
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ d c n hT hΔ hDT hd hc hcQ hn b m
  let Q : ℝ := (q:ℝ)*T
  have hQ : 1 ≤ Q := qT_one (q := q) hT
  have hQ0 := zero_lt_one.trans_le hQ
  have hR := radius_one hQ hL
  obtain ⟨hXl,hXu⟩ := argument_bounds hQ hL hc hcQ n hn
  obtain ⟨hY₁,hY₂⟩ := ShortUniformSeminorm.positive_scales (q := q) hd n
  rw [fourier_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hh := hb q χ T Δ (Q^(3*L)) _ _ _ hΔ hDT hR hXl hXu hY₁ hY₂ b (scale n (latticePoint 3 c⁻¹ m))
  norm_num only [Nat.cast_ofNat,show 2*12+1=25 by omega,show 12+3=15 by omega] at hh
  calc
    _ ≤ Real.sqrt (volumeScale n)*(C*(Q^(3*L))^25*T^15*(1+‖scale n (latticePoint 3 c⁻¹ m)‖)^(-12:ℝ)) := by gcongr
    _ ≤ Real.sqrt (volumeScale n)*(C*(Q^(3*L))^25*T^15*(c^12*(OffstationaryLattice.weight m)^2)) := by
      gcongr
      exact lattice_decay hc n m
    _ ≤ Q^(3*L)*(C*(Q^(3*L))^25*Q^15*((Q^L)^12*(OffstationaryLattice.weight m)^2)) := by
      gcongr
      · exact sqrt_volume_bound hQ hL n hn
      · exact height_le (q := q) hT
    _ = C*Q^(90*L+15)*(OffstationaryLattice.weight m)^2 := by
      rw [← Real.rpow_natCast (Q^(3*L)),← Real.rpow_mul hQ0.le,
        ← Real.rpow_natCast (Q^L),← Real.rpow_mul hQ0.le,← Real.rpow_natCast Q]
      have he : Q^(3*L)*Q^(3*L*(25:ℝ))*Q^(15:ℝ)*Q^(L*(12:ℝ)) = Q^(90*L+15) := by
        rw [← Real.rpow_add hQ0,← Real.rpow_add hQ0,← Real.rpow_add hQ0]
        congr 1
        ring
      calc
        _ = C*(Q^(3*L)*Q^(3*L*(25:ℝ))*Q^(15:ℝ)*Q^(L*(12:ℝ)))*(OffstationaryLattice.weight m)^2 := by ring
        _ = _ := by rw [he]

lemma exists_lattice_bound (L : ℝ) (hL : 0 ≤ L) : ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ) (n : DyadicSeries.Scale),
      1 ≤ T → 1 ≤ Δ → Δ^2 ≤ T → 0 < d → 1 ≤ c → c ≤ ((q:ℝ)*T)^L →
      (∀ i, scales n i ≤ ((q:ℝ)*T)^L) → ∀ (b : Bool) (m : Fin 3 → ℤ),
        ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n b) (latticePoint 3 c⁻¹ m)‖ ≤
          C*((q:ℝ)*T)^A*(OffstationaryLattice.weight m)^2 := by
  obtain ⟨C,hC,hb⟩ := explicit_lattice_bound L hL
  exact ⟨C,90*L+15,hC,by positivity,hb⟩

end DirichletWeylBound.AdmissibleShortUniformLattice
