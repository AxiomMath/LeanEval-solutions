module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineEvenTargetDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineCompactAdjoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffineEvenMassBounds
open Matrix UpperHalfPlane Set
open TernaryThetaAffineEvenFinite AffineEvenTargetDecay AffineCompactAdjoint
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]

def mass (χ : DirichletCharacter ℂ q) (z τ : ℍ) : ℝ := evenWeight τ*‖normalized χ z τ‖^2
lemma mass_nonneg (χ : DirichletCharacter ℂ q) (z τ : ℍ) : 0≤mass χ z τ :=
  mul_nonneg (evenWeight_pos τ).le (sq_nonneg _)

lemma mass_le (χ : DirichletCharacter ℂ q) (z τ : ℍ) {a C : ℝ}
    (ha : 0<a) (h : ‖raw χ z τ‖≤C*Real.exp (-a*τ.im)) :
    mass χ z τ≤C^2*(1/(2*a)+2/(2*a)^2) := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  have he : (Real.exp (-a*τ.im))^2=Real.exp (-(2*a)*τ.im) := by
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  rw [mul_pow,he] at hs
  have hsqrt : Real.sqrt τ.im≤1+τ.im := by
    have hsq := Real.sq_sqrt τ.im_pos.le
    have hp := Real.sqrt_nonneg τ.im
    nlinarith [sq_nonneg (τ.im-1)]
  have h1 := TernaryThetaCuspPairing.polynomial_exp_bound (show 0<2*a by positivity) 1 τ.im_pos.le
  have h2 := TernaryThetaCuspPairing.polynomial_exp_bound (show 0<2*a by positivity) 2 τ.im_pos.le
  norm_num only [Nat.factorial, Nat.cast_one, Nat.cast_ofNat, pow_one] at h1 h2
  rw [mass,evenWeight,normalized,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt τ.im_pos.le]
  calc
    _≤(1+τ.im)*(τ.im*(C^2*Real.exp (-(2*a)*τ.im))) :=
      mul_le_mul hsqrt (mul_le_mul_of_nonneg_left hs τ.im_pos.le) (by positivity) (by positivity)
    _=C^2*(τ.im*Real.exp (-(2*a)*τ.im)+τ.im^2*Real.exp (-(2*a)*τ.im)) := by ring
    _≤C^2*(1/(2*a)+2/(2*a)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg C)

lemma compact_mass_bound (χ : DirichletCharacter ℂ q) {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    ∃B : ℝ,0≤B ∧ ∀z∈K,∀τ : ℍ,δ≤τ.im → mass χ z τ≤B := by
  obtain ⟨a,C,ha,hC,h⟩ := compact_raw_decay χ hK hδ
  exact ⟨C^2*(1/(2*a)+2/(2*a)^2),by positivity,fun z hz τ hτ=>mass_le χ z τ ha (h z hz τ hτ)⟩

lemma cusp_mass_bound (χ : DirichletCharacter ℂ q) (σ : SL(2,ℤ)) {δ : ℝ} (hδ : 0<δ) :
    ∃B : ℝ,0≤B ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im →
      mass χ (σ • z) τ≤B*z.im^16 := by
  obtain ⟨a,C,ha,hC,h⟩ := cusp_raw_decay χ σ hδ
  refine ⟨C^2*(1/(2*a)+2/(2*a)^2),by positivity,?_⟩
  intro z hx hy τ hτ
  have hd : ‖raw χ (σ • z) τ‖≤(C*z.im^6)*Real.exp (-(a/z.im^2)*τ.im) := by
    convert h z hx hy τ hτ using 1
    congr 2
    ring
  have hs := mass_le χ (σ • z) τ (show 0<a/z.im^2 by positivity) hd
  have he : (C*z.im^6)^2*(1/(2*(a/z.im^2))+2/(2*(a/z.im^2))^2)=
      C^2/(2*a)*z.im^14+C^2*2/(2*a)^2*z.im^16 := by
    have hz := z.im_pos.ne'
    have haa := ha.ne'
    field_simp
    <;> ring
  rw [he] at hs
  have hy14 : z.im^14≤z.im^16 := pow_le_pow_right₀ hy (by norm_num)
  calc
    _≤C^2/(2*a)*z.im^14+C^2*2/(2*a)^2*z.im^16 := hs
    _≤C^2/(2*a)*z.im^16+C^2*2/(2*a)^2*z.im^16 :=
      add_le_add (mul_le_mul_of_nonneg_left hy14 (show 0≤C^2/(2*a) by positivity)) le_rfl
    _=_ := by ring

end DirichletWeylBound.AffineEvenMassBounds
