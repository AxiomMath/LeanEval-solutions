module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineOddTargetDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineCompactAdjoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffineOddMassBounds
open Matrix UpperHalfPlane Set
open TernaryThetaAffineOddFinite AffineCompactAdjoint
open AffineOddTargetDecay TernaryThetaOddWeight
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]
def mass (χ : DirichletCharacter ℂ q) (z τ : ℍ) : ℝ := oddWeight τ*‖normalized χ z τ‖^2
lemma mass_nonneg (χ : DirichletCharacter ℂ q) (z τ : ℍ) : 0≤mass χ z τ :=
  mul_nonneg (oddWeight_pos τ).le (sq_nonneg _)

lemma normalized_sq_le (χ : DirichletCharacter ℂ q) (z τ : ℍ)
    {a C : ℝ} (ha : 0<a) (h : ‖raw χ z τ‖≤C*Real.exp (-a*τ.im)) :
    ‖normalized χ z τ‖^2≤C^2*6/(2*a)^3 := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  have he : (Real.exp (-a*τ.im))^2=Real.exp (-(2*a)*τ.im) := by
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  rw [mul_pow,he] at hs
  rw [normalized,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg τ.im_pos.le _),height_three_half_square _ τ.im_pos]
  calc
    _≤τ.im^3*(C^2*Real.exp (-(2*a)*τ.im)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _=C^2*(τ.im^3*Real.exp (-(2*a)*τ.im)) := by ring
    _≤C^2*(((3:ℕ).factorial:ℝ)/(2*a)^3) :=
      mul_le_mul_of_nonneg_left (TernaryThetaCuspPairing.polynomial_exp_bound
        (show 0<2*a by positivity) 3 τ.im_pos.le) (sq_nonneg C)
    _=_ := by norm_num;ring

lemma compact_normalized_bound (χ : DirichletCharacter ℂ q)
    {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    ∃B : ℝ,0≤B ∧ ∀z∈K,∀τ : ℍ,δ≤τ.im → ‖normalized χ z τ‖^2≤B := by
  obtain ⟨a,C,ha,hC,h⟩ := compact_raw_decay χ hK hδ
  exact ⟨C^2*6/(2*a)^3,by positivity,fun z hz τ hτ=>normalized_sq_le χ z τ ha (h z hz τ hτ)⟩

lemma cusp_normalized_bound (χ : DirichletCharacter ℂ q) (σ : SL(2,ℤ))
    {δ : ℝ} (hδ : 0<δ) :
    ∃B : ℝ,0≤B ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im →
      ‖normalized χ (σ • z) τ‖^2≤B*z.im^18 := by
  obtain ⟨a,C,ha,hC,h⟩ := cusp_raw_decay χ σ hδ
  refine ⟨C^2*6/(2*a)^3,by positivity,?_⟩
  intro z hx hy τ hτ
  have hd : ‖raw χ (σ • z) τ‖≤(C*z.im^6)*Real.exp (-(a/z.im^2)*τ.im) := by
    convert h z hx hy τ hτ using 1
    congr 2
    ring
  have hs := normalized_sq_le χ (σ • z) τ (show 0<a/z.im^2 by positivity) hd
  have he : (C*z.im^6)^2*6/(2*(a/z.im^2))^3=C^2*6/(2*a)^3*z.im^18 := by
    have hz := z.im_pos.ne'
    have haa := ha.ne'
    field_simp
  rwa [he] at hs

lemma compact_mass_bound (χ : DirichletCharacter ℂ q) {K : Set ℍ} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0<δ) :
    ∃B : ℝ,0≤B ∧ ∀z∈K,∀τ : ℍ,δ≤τ.im → mass χ z τ≤B := by
  obtain ⟨B,hB,h⟩ := compact_normalized_bound χ hK hδ
  refine ⟨B/Real.sqrt δ,by positivity,?_⟩
  intro z hz τ hτ
  simpa only [mass,oddWeight,div_eq_mul_inv,mul_comm] using
    div_le_div₀ hB (h z hz τ hτ) (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt hτ)

lemma cusp_mass_bound (χ : DirichletCharacter ℂ q) (σ : SL(2,ℤ)) {δ : ℝ} (hδ : 0<δ) :
    ∃B : ℝ,0≤B ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im →
      mass χ (σ • z) τ≤B*z.im^18 := by
  obtain ⟨B,hB,h⟩ := cusp_normalized_bound χ σ hδ
  refine ⟨B/Real.sqrt δ,by positivity,?_⟩
  intro z hx hy τ hτ
  have hd := div_le_div₀ (mul_nonneg hB (by positivity)) (h z hx hy τ hτ)
    (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt hτ)
  simpa only [mass,oddWeight,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hd

end DirichletWeylBound.AffineOddMassBounds
