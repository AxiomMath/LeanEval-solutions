module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.BandCurvatureEnvelope

/-- Genuine middle-band curvature and complementary nonstationarity imply a pointwise
frequency envelope at the original positive scale, with arbitrary polynomial tail order. -/
theorem exists_bound {K : ℝ}(hK : 1≤K)(N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{E : Type*}[NormedAddCommGroup E]{f : ℝ→E}{H A : ℝ},
      1≤H → 0≤A →
      (∀y : ℝ,(K*|y|≤H ∨ 4*K*H≤|y|) → ‖f y‖≤A/(H+|y|)^(N+1)) →
      (∀y : ℝ,y≠0 → ‖f y‖≤A/Real.sqrt |y|) →
      ∀y : ℝ,‖f y‖≤C*A/Real.sqrt H/(1+|y|/H)^N := by
  have hK0 : 0<K := lt_of_lt_of_le zero_lt_one hK
  let C := Real.sqrt K*(1+4*K)^N+1
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro E _ f H A hH hA hoff hcurv y
  have hH0 : 0<H := lt_of_lt_of_le zero_lt_one hH
  have hsH : 0<Real.sqrt H := Real.sqrt_pos.mpr hH0
  let V := 1+|y|/H
  have hV : 1≤V := by dsimp [V];exact le_add_of_nonneg_right (div_nonneg (abs_nonneg y) hH0.le)
  have hV0 : 0<V := lt_of_lt_of_le zero_lt_one hV
  have hVpow : 0<V^N := pow_pos hV0 N
  have hfactor : H+|y|=H*V := by dsimp [V];field_simp
  apply (le_div_iff₀ hVpow).mpr
  by_cases hout : K*|y|≤H ∨ 4*K*H≤|y|
  · have hden : Real.sqrt H*V^N≤(H+|y|)^(N+1) := by
      rw [hfactor,mul_pow]
      apply mul_le_mul
      · exact (Real.sqrt_le_self_iff.mpr (.inr hH)).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hH (Nat.succ_pos N))
      · exact pow_le_pow_right₀ hV (Nat.le_succ N)
      · exact pow_nonneg hV0.le N
      · exact pow_nonneg hH0.le (N+1)
    have hb : ‖f y‖≤A/(Real.sqrt H*V^N) :=
      (hoff y hout).trans (div_le_div_of_nonneg_left hA (mul_pos hsH hVpow) hden)
    calc
      _ ≤ A/(Real.sqrt H*V^N)*V^N := mul_le_mul_of_nonneg_right hb hVpow.le
      _ = A/Real.sqrt H := by field_simp
      _ ≤ C*A/Real.sqrt H := by
        apply div_le_div_of_nonneg_right _ hsH.le
        have hC : 1≤C := by dsimp [C];exact le_add_of_nonneg_left (by positivity)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hA
  · have hlo : H<K*|y| := lt_of_not_ge (fun h=>hout (.inl h))
    have hhi : |y|<4*K*H := lt_of_not_ge (fun h=>hout (.inr h))
    have hy : y≠0 := by
      intro he
      subst y
      simp only [abs_zero,mul_zero] at hlo
      exact (not_lt_of_ge hH0.le) hlo
    have hs : Real.sqrt H≤Real.sqrt K*Real.sqrt |y| := by
      rw [←Real.sqrt_mul hK0.le]
      exact Real.sqrt_le_sqrt hlo.le
    have hb : ‖f y‖≤A*Real.sqrt K/Real.sqrt H := by
      apply (hcurv y hy).trans
      apply (div_le_div_iff₀ (Real.sqrt_pos.mpr (abs_pos.mpr hy)) hsH).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hs hA]
    have hVN : V^N≤(1+4*K)^N := by
      apply pow_le_pow_left₀ hV0.le
      have hh := (div_le_iff₀ hH0).mpr hhi.le
      dsimp [V]
      linarith only [hh]
    calc
      _ ≤ (A*Real.sqrt K/Real.sqrt H)*(1+4*K)^N :=
        mul_le_mul hb hVN hVpow.le (by positivity)
      _ ≤ C*A/Real.sqrt H := by
        dsimp [C]
        have hh : 0≤A/Real.sqrt H := div_nonneg hA hsH.le
        have he : (Real.sqrt K*(1+4*K)^N+1)*A/Real.sqrt H=
            (A*Real.sqrt K/Real.sqrt H)*(1+4*K)^N+A/Real.sqrt H := by ring
        rw [he]
        exact le_add_of_nonneg_right hh

end DirichletWeylBound.BandCurvatureEnvelope
