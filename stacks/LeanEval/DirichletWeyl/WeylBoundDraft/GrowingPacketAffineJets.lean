module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketElementaryJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaHeightSaving

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GrowingPacketAffineJets

open Complex Set Filter Metric Finset
open scoped Topology ContDiff

lemma norm_iteratedDeriv_affine {f : ℝ → ℂ} (n : ℕ) (hf : ContDiff ℝ n f) (b Δ u : ℝ) :
    ‖iteratedDeriv n (fun x : ℝ => f (b+Δ*x)) u‖ = |Δ|^n*‖iteratedDeriv n f (b+Δ*u)‖ := by
  change ‖iteratedDeriv n (fun x : ℝ => (fun z : ℝ => f (b+z)) (Δ*x)) u‖ = _
  have hs : ContDiff ℝ n (fun z : ℝ => f (b+z)) := hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_comp_const_smul hs Δ,iteratedDeriv_comp_const_add,norm_smul,Real.norm_eq_abs,abs_pow]

lemma near_height {T Δ b u : ℝ} (hT : 8 ≤ T) (hΔ : 1 ≤ Δ) (hb : |b| = T)
    (hu : |u| ≤ T/(2*Δ)) : 4 ≤ |b+Δ*u| ∧ T/2 ≤ |b+Δ*u| := by
  have hΔ0 : 0 < Δ := by linarith
  have hu' : Δ*|u| ≤ T/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*Δ)).mp hu
    nlinarith
  have htri := abs_add_le (b+Δ*u) (-Δ*u)
  rw [show b+Δ*u+-Δ*u=b by ring,abs_mul,abs_neg,abs_of_pos hΔ0,hb] at htri
  constructor <;> linarith

lemma affine_ratio_le {T Δ b : ℝ} (hT : 0 < T) (hΔ : 0 ≤ Δ) (hΔT : Δ ≤ T) (hb : |b| ≤ T) (u : ℝ) :
    |b+Δ*u|/T ≤ 1+|u| := by
  apply (div_le_iff₀ hT).mpr
  have h := abs_add_le b (Δ*u)
  rw [abs_mul,abs_of_nonneg hΔ] at h
  nlinarith [mul_le_mul_of_nonneg_right hΔT (abs_nonneg u)]

lemma exists_affine_weight_jet_bound (n j k : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (b Δ u y : ℝ),
      0 ≤ Δ → 4 ≤ |b+Δ*u| → Δ ≤ 2*|b+Δ*u| → 0 < y →
      ‖iteratedDeriv n (fun x : ℝ => (y : ℂ)^k * iteratedDeriv k (GL2AFEWeight.weight χ j (b+Δ*x)) y) u‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := GL2GammaDerivative.exists_mixedJet_height_bound n j k hj
  refine ⟨C*2^n,by positivity,?_⟩
  intro q χ b Δ u y hΔ ht hΔt hy
  have hf : ContDiff ℝ n (fun t : ℝ => iteratedDeriv k (GL2AFEWeight.weight χ j t) y) :=
    (GL2GammaDerivative.contDiff_mixed_weight χ j hj k hy).of_le (by simp)
  rw [iteratedDeriv_const_mul_field,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,
    norm_iteratedDeriv_affine n hf,abs_of_nonneg hΔ]
  have ht0 : 0 < |b+Δ*u| := by linarith
  calc
    _ = Δ^n*(y^k*‖iteratedDeriv n (fun t : ℝ => iteratedDeriv k (GL2AFEWeight.weight χ j t) y) (b+Δ*u)‖) := by ring
    _ ≤ Δ^n*(C/|b+Δ*u|^n) := mul_le_mul_of_nonneg_left (hb q χ (b+Δ*u) y ht hy) (by positivity)
    _ = C*(Δ/|b+Δ*u|)^n := by rw [div_pow]; ring
    _ ≤ _ := by gcongr; exact (div_le_iff₀ ht0).mpr (by linarith)

lemma contDiff_tanh_pi (n : ℕ) : ContDiff ℝ n (fun u : ℝ => (Real.tanh (Real.pi*u) : ℂ)) := by
  have he : (fun u : ℝ => (Real.tanh (Real.pi*u) : ℂ)) =
      fun u : ℝ => Complex.tanh ((Real.pi*u : ℝ) : ℂ) := by funext u; exact Complex.ofReal_tanh _
  rw [he]
  exact (GrowingPacketTanhJets.contDiff_tanh n).comp (contDiff_const.mul contDiff_id)

lemma exists_affine_tanh_jet_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (b Δ u : ℝ),
    0 ≤ Δ → 2 ≤ |b+Δ*u| → Δ ≤ 2*|b+Δ*u| →
    ‖iteratedDeriv n (fun x : ℝ => (Real.tanh (Real.pi*(b+Δ*x)) : ℂ)) u‖ ≤ C := by
  refine ⟨(n.factorial : ℝ)*4*2^n*2^n,by positivity,?_⟩
  intro b Δ u hΔ ht hΔt
  rw [norm_iteratedDeriv_affine n (contDiff_tanh_pi n),abs_of_nonneg hΔ]
  have ht0 : 0 < |b+Δ*u| := by linarith
  calc
    _ ≤ Δ^n*((n.factorial : ℝ)*4*2^n/|b+Δ*u|^n) :=
      mul_le_mul_of_nonneg_left (GrowingPacketTanhJets.norm_iteratedDeriv_tanh_pi n ht) (by positivity)
    _ = ((n.factorial : ℝ)*4*2^n)*(Δ/|b+Δ*u|)^n := by rw [div_pow]; ring
    _ ≤ _ := by gcongr; exact (div_le_iff₀ ht0).mpr (by linarith)

lemma norm_iteratedDeriv_affine_ratio (n : ℕ) {T Δ b : ℝ}
    (hT : 0 < T) (hΔ : 0 ≤ Δ) (hΔT : Δ ≤ T) (hb : |b| ≤ T) (u : ℝ) :
    ‖iteratedDeriv n (fun x : ℝ => ((b+Δ*x : ℝ) : ℂ)/(T : ℂ)) u‖ ≤ 1+|u| := by
  have he : (fun x : ℝ => ((b+Δ*x : ℝ) : ℂ)/(T : ℂ)) =
      fun x : ℝ => ((b : ℂ)+(Δ : ℂ)*(x : ℂ))/(T : ℂ) := by funext x; push_cast; rfl
  rw [he,SpectralCauchy.iteratedDeriv_real_eq
    (f := fun z : ℂ => ((b : ℂ)+(Δ : ℂ)*z)/(T : ℂ)) (fun t => by fun_prop)]
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero]
    rw [show (b : ℂ)+(Δ : ℂ)*(u : ℂ) = ((b+Δ*u : ℝ) : ℂ) by push_cast; rfl,
      norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hT]
    exact affine_ratio_le hT hΔ hΔT hb u
  | succ n =>
    rw [iteratedDeriv_div_const,iteratedDeriv_const_add (Nat.succ_pos n),iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_id]
    cases n with
    | zero =>
      simp only [Nat.zero_add,Nat.succ_eq_add_one,show ¬(1 : ℕ)=0 by omega,ite_false,ite_true,mul_one]
      rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hΔ,abs_of_pos hT]
      exact ((div_le_one hT).mpr hΔT).trans (by linarith [abs_nonneg u])
    | succ n => simp; positivity

end DirichletWeylBound.GrowingPacketAffineJets
