module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedLeftPrincipalFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedLeftPrincipalWidth
open Real

/-- Width absorption uses the genuine upper bound and a fixed left contour; all finite-y
and principal normalizations remain literal. -/
theorem exists_bound (ε B : ℝ) (hε : 0<ε) (hB : 1≤B) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ θ : ℝ) (M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T →
      Δ≤T^(ε/18) → 0≤θ →
      ‖SelectedLeftPrincipalFamily.value χ T Δ θ M K (PrincipalContourChoice.left (ε/2)) B‖≤
        C*Δ*T*((q:ℝ)*T)^ε/(q:ℝ) := by
  obtain ⟨C,hC,hb⟩ := SelectedLeftPrincipalFamily.exists_bound (ε/2) B (by positivity) hB
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ T Δ θ M K hT hΔ hDT hw hθ
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hQ : 0<(q:ℝ)*T := mul_pos (by exact_mod_cast NeZero.pos q) hT0
  have hΔ0 : 0≤Δ := by linarith
  have hd9 : Δ^9≤((q:ℝ)*T)^(ε/2) := by
    calc
      _ ≤ (T^(ε/18))^9 := pow_le_pow_left₀ hΔ0 hw _
      _ = T^(ε/2) := by rw [←Real.rpow_mul_natCast hT0.le];congr 1;norm_num;ring
      _ ≤ _ := Real.rpow_le_rpow hT0.le (le_mul_of_one_le_left hT0.le hq1) (by positivity)
  calc
    _ ≤ C*Δ^10*T*((q:ℝ)*T)^(ε/2)/(q:ℝ) := hb q hq χ hχ T Δ θ M K hT hΔ hDT hθ
    _ = ((C*Δ*T)*(Δ^9*((q:ℝ)*T)^(ε/2)))/(q:ℝ) := by ring
    _ ≤ ((C*Δ*T)*(((q:ℝ)*T)^(ε/2)*((q:ℝ)*T)^(ε/2)))/(q:ℝ) := by gcongr
    _ = _ := by rw [←Real.rpow_add hQ,show ε/2+ε/2=ε by ring]

/-- A true positive power width yields the requested Delta*T main scale, with the stronger
1/q factor and constants uniform in the chosen width exponent. -/
theorem exists_power_width_bound (ε B : ℝ) (hε : 0<ε) (hB : 1≤B) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T δ θ : ℝ) (M K : ℕ),64*Real.pi≤T → 0<δ → δ≤min (1/2) (ε/18) → 0≤θ →
      ‖SelectedLeftPrincipalFamily.value χ T (T^δ) θ M K (PrincipalContourChoice.left (ε/2)) B‖≤
        C*T^δ*T*((q:ℝ)*T)^ε/(q:ℝ) := by
  obtain ⟨C,hC,hb⟩ := exists_bound ε B hε hB
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ T δ θ M K hT hδ hδmax hθ
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := lt_of_lt_of_le zero_lt_one hT1
  have hδhalf : δ≤1/2 := hδmax.trans (min_le_left _ _)
  have hδeps : δ≤ε/18 := hδmax.trans (min_le_right _ _)
  have hsq : (T^δ)^2≤T := by
    rw [←Real.rpow_mul_natCast hT0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : δ*(2:ℝ)≤1)).trans_eq (Real.rpow_one T)
  exact hb q hq χ hχ T (T^δ) θ M K hT (Real.one_le_rpow hT1 hδ.le) hsq
    (Real.rpow_le_rpow_of_exponent_le hT1 hδeps) hθ

end DirichletWeylBound.SelectedLeftPrincipalWidth
