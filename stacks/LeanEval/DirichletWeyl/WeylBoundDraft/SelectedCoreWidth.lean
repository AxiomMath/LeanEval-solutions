module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedCoreWidth
open Real

/-- A genuine width upper bound absorbs the nine extra width powers. This is not inferred
from the lower-width hypothesis used to control remainder terms. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ θ : ℝ) (M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T →
      Δ≤T^(ε/18) → 0≤θ → ∀c : ℝ,0<c → c<1/2 →
      ‖SelectedCoreFamily.value χ T Δ θ M K-SelectedCoreFamily.principal χ T Δ θ M K c‖≤
        C*Δ*T*((q:ℝ)*T)^ε := by
  obtain ⟨C,hC,hb⟩ := SelectedCoreFamily.exists_bound hA hprime (ε/2) (by positivity)
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ T Δ θ M K hT hΔ hDT hw hθ c hc hc1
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
    _ ≤ C*Δ^10*T*((q:ℝ)*T)^(ε/2) := hb q hq χ hχ T Δ θ M K hT hΔ hDT hθ c hc hc1
    _ = (C*Δ*T)*(Δ^9*((q:ℝ)*T)^(ε/2)) := by ring
    _ ≤ (C*Δ*T)*(((q:ℝ)*T)^(ε/2)*((q:ℝ)*T)^(ε/2)) := by gcongr
    _ = _ := by rw [←Real.rpow_add hQ,show ε/2+ε/2=ε by ring]

/-- A fixed positive power width can satisfy both the analytic remainder lower bound and
the main-term upper bound; the resulting constant remains uniform in the chosen exponent. -/
theorem exists_power_width_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T δ θ : ℝ) (M K : ℕ),64*Real.pi≤T → 0<δ → δ≤min (1/2) (ε/18) →
      0≤θ → ∀c : ℝ,0<c → c<1/2 →
      ‖SelectedCoreFamily.value χ T (T^δ) θ M K-SelectedCoreFamily.principal χ T (T^δ) θ M K c‖≤
        C*T^δ*T*((q:ℝ)*T)^ε := by
  obtain ⟨C,hC,hb⟩ := exists_bound hA hprime ε hε
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ T δ θ M K hT hδ hδmax hθ c hc hc1
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := lt_of_lt_of_le zero_lt_one hT1
  have hδhalf : δ≤1/2 := hδmax.trans (min_le_left _ _)
  have hδeps : δ≤ε/18 := hδmax.trans (min_le_right _ _)
  have hsq : (T^δ)^2≤T := by
    rw [←Real.rpow_mul_natCast hT0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : δ*(2:ℝ)≤1)).trans_eq (Real.rpow_one T)
  exact hb q hq χ hχ T (T^δ) θ M K hT (Real.one_le_rpow hT1 hδ.le) hsq
    (Real.rpow_le_rpow_of_exponent_le hT1 hδeps) hθ c hc hc1

end DirichletWeylBound.SelectedCoreWidth
