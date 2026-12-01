module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ResiduePowerAlgebra
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalConductorGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalResidueExpansion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalResidueBound
open Complex Real MeasureTheory Set ProductMellin PrincipalResidueStrata PrincipalDualRegularization
open scoped ContDiff

/-- Explicit order-thirteen Mellin seminorm bound on the compact range of true residue real parts. -/
def MellinBound (f : Space 4 → ℂ) (c B : ℝ) : Prop :=
  ∀ σ : Fin 4 → ℝ, (∀ i, σ i ∈ Icc (1-c) 1) → ∀ t : Space 4,
    (1+‖t‖)^13*‖verticalSpectrum f σ t‖ ≤ B

/-- Every genuine smooth compact Mellin weight has the specified finite strip seminorm. -/
theorem exists_mellinBound {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b) (c : ℝ) :
    ∃ B : ℝ, 0 < B ∧ MellinBound f c B := by
  obtain ⟨B,hB,hbound⟩ := UniformMellinDecay.uniform_vertical_decay hf ha hs
    (isCompact_Icc : IsCompact (Icc (fun _ : Fin 4 => 1-c) (fun _ => 1))) 13
  refine ⟨B,hB,?_⟩
  intro σ hσ t
  exact hbound σ ⟨fun i => (hσ i).1,fun i => (hσ i).2⟩ t

theorem realParts_mem (S : Finset (Fin 4)) {c : ℝ} (hc : 0 ≤ c) (i : Fin 4) :
    realParts S (fun _ => 1-c) i ∈ Icc (1-c) 1 := by
  unfold realParts
  split <;> constructor <;> linarith

theorem norm_realParts_le (S : Finset (Fin 4)) {c : ℝ} (hc : 0 < c) (hc' : c < 1/2) :
    ‖realParts S (fun _ => 1-c)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [(realParts_mem S hc.le i).1],(realParts_mem S hc.le i).2⟩

/-- The fixed real coordinates cost at most the explicit factor three in the sup complex norm. -/
theorem line_norm_le (S : Finset (Fin 4)) {c : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (y : Remaining S) : 1+‖line S (fun _ => 1-c) y‖ ≤ 3*(1+‖imaginary S y‖) := by
  have hb := ProductMellinShift.norm_verticalLine_le (realParts S (fun _ => 1-c)) (imaginary S y)
  have hr := norm_realParts_le S hc hc'
  change 1+‖verticalLine (realParts S (fun _ => 1-c)) (imaginary S y)‖ ≤ _
  nlinarith [norm_nonneg (imaginary S y)]

/-- Order thirteen minus the genuine principal degree eight gives a fifth-power majorant. -/
theorem mellin_majorant {f : Space 4 → ℂ} {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hb : MellinBound f c B) (S : Finset (Fin 4)) (y : Remaining S) :
    (1+‖imaginary S y‖)^8 * ‖mellin f (line S (fun _ => 1-c) y)‖ ≤ B/(1+‖y‖)^5 := by
  have h := hb (realParts S (fun _ => 1-c)) (realParts_mem S hc.le) (imaginary S y)
  have hm : (1+‖imaginary S y‖)^8 * ‖mellin f (line S (fun _ => 1-c) y)‖ ≤ B/(1+‖imaginary S y‖)^5 := by
    apply (le_div_iff₀ (by positivity : 0 < (1+‖imaginary S y‖)^5)).mpr
    calc
      _ = (1+‖imaginary S y‖)^13 * ‖mellin f (line S (fun _ => 1-c) y)‖ := by ring
      _ ≤ B := h
  apply hm.trans
  apply div_le_div_of_nonneg_left hB (by positivity)
  gcongr
  exact norm_le_imaginary S y

/-- The denominator retains exactly one factor c for each remaining coordinate. -/
theorem denominator_bound (S : Finset (Fin 4)) {c : ℝ} (hc : 0 < c) (y : Remaining S) :
    ‖(denominator S (line S (fun _ => 1-c) y))⁻¹‖ ≤ (c⁻¹)^(4-S.card) := by
  rw [← card_free]
  apply norm_inv_denominator_le S (fun _ => 1-c) y hc
  intro i
  have he : 1-c-1 = -c := by ring
  simp [he,abs_of_pos hc]

/-- Quantitative true-stratum majorant with its exact denominator-dimension factor. -/
theorem integrand_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {f : Space 4 → ℂ} {c ε C B : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hb : MellinBound f c B)
    (hR : ∀ s : Fin 4 → ℂ, (∀ i, 1-c ≤ (s i).re) →
      ‖regularized χ s‖ ≤ C*(q : ℝ)^(c+ε)*(1+‖s‖)^8)
    (S : Finset (Fin 4)) (y : Remaining S) :
    ‖integrand χ f S (fun _ => 1-c) y‖ ≤
      (3^8*C*B*(q : ℝ)^(c+ε)*(c⁻¹)^(4-S.card))/(1+‖y‖)^5 := by
  have hs : ∀ i, 1-c ≤ (line S (fun _ => 1-c) y i).re := by
    intro i
    simpa [line,verticalLine] using (realParts_mem S hc.le i).1
  have hr : ‖regularized χ (line S (fun _ => 1-c) y)‖ ≤
      (3^8*C*(q : ℝ)^(c+ε))*(1+‖imaginary S y‖)^8 := by
    calc
      _ ≤ C*(q : ℝ)^(c+ε)*(1+‖line S (fun _ => 1-c) y‖)^8 := hR _ hs
      _ ≤ C*(q : ℝ)^(c+ε)*(3*(1+‖imaginary S y‖))^8 := by
        gcongr
        exact line_norm_le S hc hc' y
      _ = _ := by rw [mul_pow]; ring
  rw [integrand,div_eq_mul_inv,norm_mul,norm_mul]
  calc
    _ ≤ ‖mellin f (line S (fun _ => 1-c) y)‖ *
        ((3^8*C*(q : ℝ)^(c+ε))*(1+‖imaginary S y‖)^8)*(c⁻¹)^(4-S.card) := by
      gcongr
      exact denominator_bound S hc y
    _ = (3^8*C*(q : ℝ)^(c+ε)*(c⁻¹)^(4-S.card))*
        ((1+‖imaginary S y‖)^8*‖mellin f (line S (fun _ => 1-c) y)‖) := by ring
    _ ≤ (3^8*C*(q : ℝ)^(c+ε)*(c⁻¹)^(4-S.card))*(B/(1+‖y‖)^5) :=
      mul_le_mul_of_nonneg_left (mellin_majorant hc hB hb S y) (by positivity)
    _ = _ := by ring

/-- Universal kernel mass in the genuine remaining dimension, including dimension zero. -/
def kernelMass (S : Finset (Fin 4)) : ℝ := ∫ y : Remaining S, 1/(1+‖y‖)^5

theorem kernelMass_nonneg (S : Finset (Fin 4)) : 0 ≤ kernelMass S := integral_nonneg (fun _ => by positivity)

/-- Uniform true-residue integral bound while retaining its exact c to the remaining-dimension power. -/
theorem exists_integral_bound (c ε : ℝ) (hc : 0 < c) (hc' : c < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ (f : Space 4 → ℂ) (a b : Fin 4 → ℝ), ContDiff ℝ ∞ f →
      (∀ i, 0 < a i) → Function.support f ⊆ box a b →
      ∀ B : ℝ, 0 ≤ B → MellinBound f c B → ∀ S : Finset (Fin 4),
      ‖PrincipalResidueStrata.integral χ f S (fun _ => 1-c)‖ ≤
        C*B*(q : ℝ)^(c+ε)*(c⁻¹)^(4-S.card) := by
  obtain ⟨D,hD,hreg⟩ := PrincipalConductorGrowth.exists_regularized_bound (1-c) ε (by linarith) (by linarith) hε
  let J : ℝ := ∑ S : Finset (Fin 4), kernelMass S
  have hJ : 0 ≤ J := Finset.sum_nonneg (fun S _ => kernelMass_nonneg S)
  refine ⟨3^8*D*(J+1),by positivity,?_⟩
  intro q _ hq χ hχ f a b hf ha hs B hB hb S
  have hi := PrincipalResidueExpansion.integrable_sides hq χ hχ hf ha hs hc hc' S ∅
  have hir : Integrable (integrand χ f S (fun _ => 1-c)) := by
    convert hi using 1
    funext y
    congr 1
  have hbnd := integrand_le χ hc hc' hD.le hB hb
    (by simpa only [sub_sub_cancel] using hreg q hq χ hχ) S
  have hmass : kernelMass S ≤ J := Finset.single_le_sum (fun R _ => kernelMass_nonneg R) (Finset.mem_univ S)
  let A : ℝ := 3^8*D*B*(q : ℝ)^(c+ε)*(c⁻¹)^(4-S.card)
  calc
    _ ≤ ∫ y : Remaining S, ‖integrand χ f S (fun _ => 1-c) y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Remaining S, A/(1+‖y‖)^5 := integral_mono hir.norm (integrable_fifth S A) hbnd
    _ = A*kernelMass S := by simp only [div_eq_mul_inv,integral_const_mul,kernelMass,one_mul]
    _ ≤ A*(J+1) := mul_le_mul_of_nonneg_left (by linarith) (by dsimp [A]; positivity)
    _ = _ := by dsimp [A]; ring

/-- One constant controls all sixteen actual residue dimensions. -/
theorem exists_uniform_integral_bound (c ε : ℝ) (hc : 0 < c) (hc' : c < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ (f : Space 4 → ℂ) (a b : Fin 4 → ℝ), ContDiff ℝ ∞ f →
      (∀ i, 0 < a i) → Function.support f ⊆ box a b →
      ∀ B : ℝ, 0 ≤ B → MellinBound f c B → ∀ S : Finset (Fin 4),
      ‖PrincipalResidueStrata.integral χ f S (fun _ => 1-c)‖ ≤ C*B*(q : ℝ)^(c+ε) := by
  obtain ⟨D,hD,hbound⟩ := exists_integral_bound c ε hc hc' hε
  refine ⟨D*(c⁻¹)^4,by positivity,?_⟩
  intro q _ hq χ hχ f a b hf ha hs B hB hb S
  calc
    _ ≤ D*B*(q : ℝ)^(c+ε)*(c⁻¹)^(4-S.card) := hbound q hq χ hχ f a b hf ha hs B hB hb S
    _ ≤ D*B*(q : ℝ)^(c+ε)*(c⁻¹)^4 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ResiduePowerAlgebra.inverse_dimension_le hc (by linarith) S.card
    _ = _ := by ring

/-- Choosing the positive contour separation first absorbs its loss into any prescribed epsilon. -/
theorem exists_epsilon_integral_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ (f : Space 4 → ℂ) (a b : Fin 4 → ℝ), ContDiff ℝ ∞ f →
      (∀ i, 0 < a i) → Function.support f ⊆ box a b →
      ∀ B : ℝ, 0 ≤ B → MellinBound f c B → ∀ S : Finset (Fin 4),
      ‖PrincipalResidueStrata.integral χ f S (fun _ => 1-c)‖ ≤ C*B*(q : ℝ)^ε := by
  obtain ⟨c,hc,hc',hce⟩ := ResiduePowerAlgebra.exists_separation ε hε
  obtain ⟨C,hC,hbound⟩ := exists_uniform_integral_bound c (ε/2) hc hc' (by positivity)
  refine ⟨c,hc,hc',C,hC,?_⟩
  intro q _ hq χ hχ f a b hf ha hs B hB hb S
  apply (hbound q hq χ hχ f a b hf ha hs B hB hb S).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (NeZero.one_le : 1 ≤ q))
  exact hce

/-- The exact full principal residue sum. -/
def residueSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f : Space 4 → ℂ) (c : ℝ) : ℂ :=
  ∑ S : Finset (Fin 4), (2*π : ℂ)^S.card * PrincipalResidueStrata.integral χ f S (fun _ => 1-c)

/-- The entire sixteen-term principal contribution obeys the same uniform conductor exponent. -/
theorem exists_residueSum_bound (c ε : ℝ) (hc : 0 < c) (hc' : c < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ (f : Space 4 → ℂ) (a b : Fin 4 → ℝ), ContDiff ℝ ∞ f →
      (∀ i, 0 < a i) → Function.support f ⊆ box a b →
      ∀ B : ℝ, 0 ≤ B → MellinBound f c B →
      ‖residueSum χ f c‖ ≤ C*B*(q : ℝ)^(c+ε) := by
  obtain ⟨D,hD,hbound⟩ := exists_uniform_integral_bound c ε hc hc' hε
  let K : ℝ := ∑ S : Finset (Fin 4), ‖(2*π : ℂ)^S.card‖
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨(K+1)*D,by positivity,?_⟩
  intro q _ hq χ hχ f a b hf ha hs B hB hb
  calc
    _ ≤ ∑ S : Finset (Fin 4), ‖(2*π : ℂ)^S.card * PrincipalResidueStrata.integral χ f S (fun _ => 1-c)‖ := norm_sum_le _ _
    _ ≤ ∑ S : Finset (Fin 4), ‖(2*π : ℂ)^S.card‖*(D*B*(q : ℝ)^(c+ε)) := by
      apply Finset.sum_le_sum
      intro S _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound q hq χ hχ f a b hf ha hs B hB hb S) (norm_nonneg _)
    _ = K*(D*B*(q : ℝ)^(c+ε)) := by rw [← Finset.sum_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (show K ≤ K+1 by linarith) (show 0 ≤ D*B*(q : ℝ)^(c+ε) by positivity)
      nlinarith only [h]

end DirichletWeylBound.PrincipalResidueBound
