module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedSmallNarrowFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedSmallNarrowWidth
open Real

/-- A genuine width upper bound absorbs the twenty-two extra width powers after choosing positive
narrow, transition and right-contour parameters. The original narrow family is unchanged. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (η : ℝ) (hη : 0<η) :
    ∃a C : ℝ,0<a ∧ a≤1/8 ∧ 0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ : ℝ) (M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T → Δ≤T^(η/44) →
      ‖SelectedSmallNarrowFamily.value χ T Δ a a M K‖≤C*Δ*T*((q:ℝ)*T)^η := by
  let a : ℝ := min (1/8) (η/70)
  have ha : 0<a := lt_min (by norm_num) (by positivity)
  have ha1 : a≤1/8 := min_le_left _ _
  have hae : 35*a≤η/2 := by have h := min_le_right (1/8:ℝ) (η/70);dsimp [a];linarith
  obtain ⟨C,hC,hb⟩ := SelectedSmallNarrowFamily.exists_bound hA hprime a ha (by linarith : a≤1)
  refine ⟨a,C,ha,ha1,hC,?_⟩
  intro q _ hq χ hχ T Δ M K hT hΔ hDT hw
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := by linarith
  have hQ : 0<(q:ℝ)*T := mul_pos (by exact_mod_cast NeZero.pos q) hT0
  have hQ1 : 1≤(q:ℝ)*T := one_le_mul_of_one_le_of_one_le hq1 hT1
  have hΔ0 : 0≤Δ := by linarith
  have hd22 : Δ^22≤((q:ℝ)*T)^(η/2) := by
    calc
      _ ≤ (T^(η/44))^22 := pow_le_pow_left₀ hΔ0 hw _
      _ = T^(η/2) := by rw [←Real.rpow_mul_natCast hT0.le];congr 1;norm_num;ring
      _ ≤ _ := Real.rpow_le_rpow hT0.le (le_mul_of_one_le_left hT0.le hq1) (by positivity)
  have haQ := Real.rpow_le_rpow_of_exponent_le hQ1 hae
  calc
    _ ≤ C*Δ^23*T*((q:ℝ)*T)^(35*a) := hb q hq χ hχ T Δ M K hT hΔ hDT
    _ = (C*Δ*T)*(Δ^22*((q:ℝ)*T)^(35*a)) := by ring
    _ ≤ (C*Δ*T)*(((q:ℝ)*T)^(η/2)*((q:ℝ)*T)^(η/2)) := by gcongr
    _ = _ := by rw [←Real.rpow_add hQ,show η/2+η/2=η by ring]

/-- A fixed positive power width simultaneously satisfies Delta²<=T and the true upper
width condition, uniformly throughout the displayed interval of exponents. -/
theorem exists_power_width_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (η : ℝ) (hη : 0<η) :
    ∃a C : ℝ,0<a ∧ a≤1/8 ∧ 0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T δ : ℝ) (M K : ℕ),64*Real.pi≤T → 0<δ → δ≤min (1/2) (η/44) →
      ‖SelectedSmallNarrowFamily.value χ T (T^δ) a a M K‖≤C*T^δ*T*((q:ℝ)*T)^η := by
  obtain ⟨a,C,ha,ha1,hC,hb⟩ := exists_bound hA hprime η hη
  refine ⟨a,C,ha,ha1,hC,?_⟩
  intro q _ hq χ hχ T δ M K hT hδ hδmax
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := by linarith
  have hδhalf : δ≤1/2 := hδmax.trans (min_le_left _ _)
  have hδeps : δ≤η/44 := hδmax.trans (min_le_right _ _)
  have hsq : (T^δ)^2≤T := by
    rw [←Real.rpow_mul_natCast hT0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : δ*(2:ℝ)≤1)).trans_eq (Real.rpow_one T)
  exact hb q hq χ hχ T (T^δ) M K hT (Real.one_le_rpow hT1 hδ.le) hsq
    (Real.rpow_le_rpow_of_exponent_le hT1 hδeps)

end DirichletWeylBound.SelectedSmallNarrowWidth
