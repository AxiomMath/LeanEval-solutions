module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.HOctantPoisson

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SignedPoissonMellin

open Complex Real MeasureTheory ProductMellin HOctantPoisson
open scoped ContDiff FourierTransform

abbrev Space := ProductMellin.Space 3

def sign (b : Bool) : ℝ := if b then -1 else 1

def signedPoint (c : ℝ) (e : Signs) (x : Space) : Space :=
  WithLp.toLp 2 (fun i => c⁻¹*(sign (e i)*x i))

def phase (β c : ℝ) (e : Signs) (x : Space) : ℂ :=
  Complex.exp (2*Real.pi*I*((β*(sign (e 0)*x 0)*(sign (e 1)*x 1)*(sign (e 2)*x 2)/c : ℝ):ℂ))

/-- The genuine frequency cutoff, signed cubic phase and actual Fourier weight. -/
def weight (F : Space → ℂ) (β c : ℝ) (e : Signs) (l : DyadicSeries.Scale) (x : Space) : ℂ :=
  (DyadicPoisson.value l x : ℂ)*phase β c e x*F (signedPoint c e x)

theorem contDiff_signedPoint (c : ℝ) (e : Signs) : ContDiff ℝ ∞ (signedPoint c e) := by
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro i
  exact contDiff_const.mul (contDiff_const.mul (contDiff_coordinate i))

theorem contDiff_phase (β c : ℝ) (e : Signs) : ContDiff ℝ ∞ (phase β c e) := by
  have hx (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space => sign (e i)*x i) :=
    contDiff_const.mul (contDiff_coordinate i)
  exact Complex.contDiff_exp.comp (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp ((((contDiff_const.mul (hx 0)).mul (hx 1)).mul (hx 2)).div_const c)))

theorem contDiff_weight {F : Space → ℂ} (hF : ContDiff ℝ ∞ F)
    (β c : ℝ) (e : Signs) (l : DyadicSeries.Scale) : ContDiff ℝ ∞ (weight F β c e l) :=
  ((Complex.ofRealCLM.contDiff.comp (DyadicPoisson.contDiff_value l)).mul (contDiff_phase β c e)).mul
    (hF.comp (contDiff_signedPoint c e))

def lower (l : DyadicSeries.Scale) (i : Fin 3) : ℝ := DyadicPoisson.scales l i/2

def upper (l : DyadicSeries.Scale) (i : Fin 3) : ℝ := 2*DyadicPoisson.scales l i

theorem lower_pos (l : DyadicSeries.Scale) (i : Fin 3) : 0 < lower l i :=
  div_pos (DyadicPoisson.scales_pos l i) (by norm_num)

theorem support_weight (F : Space → ℂ) (β c : ℝ) (e : Signs) (l : DyadicSeries.Scale) :
    Function.support (weight F β c e l) ⊆ box (lower l) (upper l) := by
  intro x hx
  have hv : DyadicPoisson.value l x ≠ 0 := by
    intro h0
    apply hx
    simp [weight,h0]
  exact fun i => DyadicPoisson.value_support l hv i

theorem inversion_weight {F : Space → ℂ} (hF : ContDiff ℝ ∞ F)
    (β c : ℝ) (e : Signs) (l : DyadicSeries.Scale) (σ : Fin 3 → ℝ) {x : Space} (hx : x ∈ positive) :
    weight F β c e l x = ((2*π:ℝ)^3:ℂ)⁻¹ *
      ∫ t : Space, verticalSpectrum (weight F β c e l) σ t * ∏ i, (x i:ℂ)^(-verticalLine σ t i) :=
  inversion_separated (contDiff_weight hF β c e l) (lower_pos l) (support_weight F β c e l) σ hx

theorem vertical_decay_weight {F : Space → ℂ} (hF : ContDiff ℝ ∞ F)
    (β c : ℝ) (e : Signs) (l : DyadicSeries.Scale) (σ : Fin 3 → ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Space, (1+‖t‖)^N*‖verticalSpectrum (weight F β c e l) σ t‖ ≤ C :=
  vertical_decay (contDiff_weight hF β c e l) (lower_pos l) (support_weight F β c e l) σ N

theorem integrable_vertical_weight {F : Space → ℂ} (hF : ContDiff ℝ ∞ F)
    (β c : ℝ) (e : Signs) (l : DyadicSeries.Scale) (σ : Fin 3 → ℝ) :
    Integrable (verticalSpectrum (weight F β c e l) σ) :=
  integrable_verticalSpectrum (contDiff_weight hF β c e l) (lower_pos l) (support_weight F β c e l) σ

variable {q : ℕ} [NeZero q]

def plus (χ : DirichletCharacter ℂ q) (T d c : ℝ) (k l : DyadicSeries.Scale) (e : Signs) : Space → ℂ :=
  weight (𝓕 (NormalizedDyadicWeight.plus χ T d c k)) 1 c e l

def minus (χ : DirichletCharacter ℂ q) (T d c : ℝ) (k l : DyadicSeries.Scale) (e : Signs) : Space → ℂ :=
  weight (𝓕 (NormalizedDyadicWeight.minus χ T d c k)) (-1) c e l

theorem contDiff_fourier_plus (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hc : 0 < c) (k : DyadicSeries.Scale) :
    ContDiff ℝ ∞ (𝓕 (NormalizedDyadicWeight.plus χ T d c k)) := by
  exact (𝓕 (NormalizedDyadicWeight.plusSchwartz χ hT hd hc k)).smooth _

theorem contDiff_fourier_minus (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hc : 0 < c) (k : DyadicSeries.Scale) :
    ContDiff ℝ ∞ (𝓕 (NormalizedDyadicWeight.minus χ T d c k)) := by
  exact (𝓕 (NormalizedDyadicWeight.minusSchwartz χ hT hd hc k)).smooth _

theorem contDiff_plus (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hc : 0 < c) (k l : DyadicSeries.Scale) (e : Signs) :
    ContDiff ℝ ∞ (plus χ T d c k l e) :=
  contDiff_weight (contDiff_fourier_plus χ hT hd hc k) _ _ _ _

theorem contDiff_minus (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hc : 0 < c) (k l : DyadicSeries.Scale) (e : Signs) :
    ContDiff ℝ ∞ (minus χ T d c k l e) :=
  contDiff_weight (contDiff_fourier_minus χ hT hd hc k) _ _ _ _

def point (n : PositiveFrequency) : Space := WithLp.toLp 2 (fun i => ((n i).val:ℝ))

theorem point_positive (n : PositiveFrequency) : point n ∈ positive := by
  intro i
  change (0:ℝ) < (n i).val
  exact_mod_cast (n i).property

theorem signed_real (b : Bool) (n : ℕ+) : (signed b n : ℝ) = sign b * (n.val:ℝ) := by
  cases b <;> simp [signed,sign]

theorem signed_complex (b : Bool) (n : ℕ+) : (signed b n : ℂ) = (sign b : ℂ) * (n.val:ℂ) := by
  cases b <;> simp [signed,sign]

theorem signedPoint_point (c : ℝ) (e : Signs) (n : PositiveFrequency) :
    signedPoint c e (point n) = MultidimensionalPoisson.latticePoint 3 c⁻¹ (octant e n) := by
  ext i
  simp [signedPoint,point,MultidimensionalPoisson.latticePoint,octant,signed_real]

theorem phase_plus_point (c : ℕ) [NeZero c] (e : Signs) (n : PositiveFrequency) :
    phase 1 c e (point n) = ZMod.stdAddChar (((octant e n) 0*(octant e n) 1*(octant e n) 2:ℤ):ZMod c) := by
  rw [ZMod.stdAddChar_coe]
  simp only [phase,point,one_mul]
  push_cast
  simp only [octant,signed_complex]
  congr 1
  ring

theorem phase_minus_point (c : ℕ) [NeZero c] (e : Signs) (n : PositiveFrequency) :
    phase (-1) c e (point n) = ZMod.stdAddChar ((-((octant e n) 0)*(octant e n) 1*(octant e n) 2:ℤ):ZMod c) := by
  rw [ZMod.stdAddChar_coe]
  simp only [phase,point,neg_one_mul]
  push_cast
  simp only [octant,signed_complex]
  congr 1
  ring

def plusCoefficient {r : ℕ} (χ : DirichletCharacter ℂ q) (e : Signs) (n : PositiveFrequency) : ℂ :=
  if (n 0).val.Coprime r then
    CompleteCharacterSumH.H χ (n 0).val (n 1).val ((n 2).val*(signProduct q e : ZMod q)) r else 0

def minusCoefficient {r : ℕ} (χ : DirichletCharacter ℂ q) (e : Signs) (n : PositiveFrequency) : ℂ :=
  if (n 0).val.Coprime r then
    CompleteCharacterSumH.H χ (n 0).val (n 1).val ((n 2).val*(↑(-(signProduct q e)) : ZMod q)) r else 0

theorem plus_sample {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (k l : DyadicSeries.Scale) (e : Signs) (n : PositiveFrequency) :
    (DyadicPoisson.value l (point n):ℂ)*plusTerm (r := r) χ T d k e n =
      plusCoefficient (r := r) χ e n*plus χ T d ((q*r:ℕ):ℝ) k l e (point n) := by
  simp only [plus,weight,phase_plus_point,signedPoint_point,plusTerm,plusCoefficient]
  ring

theorem minus_sample {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (k l : DyadicSeries.Scale) (e : Signs) (n : PositiveFrequency) :
    (DyadicPoisson.value l (point n):ℂ)*minusTerm (r := r) χ T d k e n =
      minusCoefficient (r := r) χ e n*minus χ T d ((q*r:ℕ):ℝ) k l e (point n) := by
  simp only [minus,weight,phase_minus_point,signedPoint_point,minusTerm,minusCoefficient]
  ring

/-- Exact Mellin separation of a genuine signed plus-octant term, including its original
cubic phase inside the smooth Mellin coefficient. -/
theorem plusTerm_mellin {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (k l : DyadicSeries.Scale) (e : Signs)
    (σ : Fin 3 → ℝ) (n : PositiveFrequency) :
    (DyadicPoisson.value l (point n):ℂ)*plusTerm (r := r) χ T d k e n =
      ((2*π:ℝ)^3:ℂ)⁻¹*plusCoefficient (r := r) χ e n *
        ∫ t : Space, verticalSpectrum (plus χ T d ((q*r:ℕ):ℝ) k l e) σ t *
          ∏ i, ((n i).val:ℂ)^(-verticalLine σ t i) := by
  have hc : (0:ℝ) < (q*r:ℕ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) (NeZero.pos r)
  rw [plus_sample]
  have h := inversion_weight (contDiff_fourier_plus χ hT hd hc k) 1 ((q*r:ℕ):ℝ) e l σ (point_positive n)
  change plus χ T d ((q*r:ℕ):ℝ) k l e (point n) = _ at h
  rw [h]
  simp only [point,Complex.ofReal_natCast,plus]
  ring

/-- The minus-octant formula has both the negative first H-frequency and the negative
cubic phase; neither is discarded by Mellin separation. -/
theorem minusTerm_mellin {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (k l : DyadicSeries.Scale) (e : Signs)
    (σ : Fin 3 → ℝ) (n : PositiveFrequency) :
    (DyadicPoisson.value l (point n):ℂ)*minusTerm (r := r) χ T d k e n =
      ((2*π:ℝ)^3:ℂ)⁻¹*minusCoefficient (r := r) χ e n *
        ∫ t : Space, verticalSpectrum (minus χ T d ((q*r:ℕ):ℝ) k l e) σ t *
          ∏ i, ((n i).val:ℂ)^(-verticalLine σ t i) := by
  have hc : (0:ℝ) < (q*r:ℕ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) (NeZero.pos r)
  rw [minus_sample]
  have h := inversion_weight (contDiff_fourier_minus χ hT hd hc k) (-1) ((q*r:ℕ):ℝ) e l σ (point_positive n)
  change minus χ T d ((q*r:ℕ):ℝ) k l e (point n) = _ at h
  rw [h]
  simp only [point,Complex.ofReal_natCast,minus]
  ring

theorem integrable_separated_weight {F : Space → ℂ} (hF : ContDiff ℝ ∞ F)
    (β c : ℝ) (e : Signs) (l : DyadicSeries.Scale) (σ : Fin 3 → ℝ) {x : Space} (hx : x ∈ positive) :
    Integrable (fun t : Space => verticalSpectrum (weight F β c e l) σ t *
      ∏ i, (x i:ℂ)^(-verticalLine σ t i)) := by
  have h := (integrable_inverse_integrand (contDiff_weight hF β c e l) (lower_pos l)
    (support_weight F β c e l) σ x).const_mul (inverseWeight σ x)
  convert h using 1
  funext t
  rw [← inverseWeight_mul_phase σ hx]
  ring

theorem tsum_frequency_cutoff (n : PositiveFrequency) :
    (∑' l : DyadicSeries.Scale, (DyadicPoisson.value l (point n):ℂ)) = 1 := by
  rw [← Complex.ofReal_tsum]
  congr 1
  apply DyadicPoisson.tsum_value
  intro i
  change (1:ℝ) ≤ (n i).val
  exact_mod_cast (n i).property

/-- The actual positive dyadic partition reconstructs each original octant term. -/
theorem tsum_cutoff_plusTerm {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (k : DyadicSeries.Scale) (e : Signs) (n : PositiveFrequency) :
    (∑' l : DyadicSeries.Scale, (DyadicPoisson.value l (point n):ℂ)*plusTerm (r := r) χ T d k e n) =
      plusTerm (r := r) χ T d k e n := by
  rw [tsum_mul_right,tsum_frequency_cutoff,one_mul]

theorem tsum_cutoff_minusTerm {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (k : DyadicSeries.Scale) (e : Signs) (n : PositiveFrequency) :
    (∑' l : DyadicSeries.Scale, (DyadicPoisson.value l (point n):ℂ)*minusTerm (r := r) χ T d k e n) =
      minusTerm (r := r) χ T d k e n := by
  rw [tsum_mul_right,tsum_frequency_cutoff,one_mul]

theorem point_ge_one (n : PositiveFrequency) (i : Fin 3) : 1 ≤ point n i := by
  change (1:ℝ) ≤ (n i).val
  exact_mod_cast (n i).property

/-- Absolute convergence survives the genuine positive frequency partition. -/
theorem summable_refined_plus {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T d : ℝ} (hT : 0 < T) (hd : 0 < d)
    (k : DyadicSeries.Scale) (e : Signs) :
    Summable (fun v : PositiveFrequency × DyadicSeries.Scale =>
      ‖(DyadicPoisson.value v.2 (point v.1):ℂ)*plusTerm (r := r) χ T d k e v.1‖) := by
  simpa only [Complex.real_smul] using DyadicSeries.summable_partition
    (plusTerm (r := r) χ T d k e) (summable_norm_plusTerm χ hχ hT hd k e)
    (fun n l => DyadicPoisson.value l (point n))
    (fun n l => DyadicSeries.weight_nonneg (fun i => point n i) l)
    (fun n => DyadicSeries.summable_weight (fun i => point n i))
    (fun n => DyadicPoisson.tsum_value (point n) (point_ge_one n))

theorem summable_refined_minus {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T d : ℝ} (hT : 0 < T) (hd : 0 < d)
    (k : DyadicSeries.Scale) (e : Signs) :
    Summable (fun v : PositiveFrequency × DyadicSeries.Scale =>
      ‖(DyadicPoisson.value v.2 (point v.1):ℂ)*minusTerm (r := r) χ T d k e v.1‖) := by
  simpa only [Complex.real_smul] using DyadicSeries.summable_partition
    (minusTerm (r := r) χ T d k e) (summable_norm_minusTerm χ hχ hT hd k e)
    (fun n l => DyadicPoisson.value l (point n))
    (fun n l => DyadicSeries.weight_nonneg (fun i => point n i) l)
    (fun n => DyadicSeries.summable_weight (fun i => point n i))
    (fun n => DyadicPoisson.tsum_value (point n) (point_ge_one n))

/-- Exact reconstruction by the smooth, phase-weighted Mellin blocks. -/
theorem plus_sum_eq_blocks {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T d : ℝ} (hT : 0 < T) (hd : 0 < d)
    (k : DyadicSeries.Scale) (e : Signs) :
    (∑' n, plusTerm (r := r) χ T d k e n) =
      ∑' l, ∑' n, plusCoefficient (r := r) χ e n*plus χ T d ((q*r:ℕ):ℝ) k l e (point n) := by
  simp_rw [← plus_sample]
  calc
    _ = ∑' n, ∑' l, (DyadicPoisson.value l (point n):ℂ)*plusTerm (r := r) χ T d k e n := by
      simp only [tsum_cutoff_plusTerm]
    _ = _ := (summable_refined_plus χ hχ hT hd k e).of_norm.tsum_comm.symm

theorem minus_sum_eq_blocks {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T d : ℝ} (hT : 0 < T) (hd : 0 < d)
    (k : DyadicSeries.Scale) (e : Signs) :
    (∑' n, minusTerm (r := r) χ T d k e n) =
      ∑' l, ∑' n, minusCoefficient (r := r) χ e n*minus χ T d ((q*r:ℕ):ℝ) k l e (point n) := by
  simp_rw [← minus_sample]
  calc
    _ = ∑' n, ∑' l, (DyadicPoisson.value l (point n):ℂ)*minusTerm (r := r) χ T d k e n := by
      simp only [tsum_cutoff_minusTerm]
    _ = _ := (summable_refined_minus χ hχ hT hd k e).of_norm.tsum_comm.symm

end DirichletWeylBound.SignedPoissonMellin
