module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroCoshLocalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroSinhLocalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSmallXTransform
open Complex Real MeasureTheory Set

/-- Literal mixed AFE jets of the full original short transform, with both carriers retained. -/
def jet {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (l m : ℕ) (T Δ y₁ y₂ x : ℝ) : ℂ :=
  if b then AdmissibleShortZeroSinhTransform.jet χ l m T Δ y₁ y₂ x
  else AdmissibleShortZeroCoshTransform.jet χ l m T Δ y₁ y₂ x

/-- Explicit cosh IBP order: n derivatives and the n+2 exterior moment suffice. -/
lemma exists_cosh_order_bound (δ B : ℝ) (hδ : 0<δ) (n l m : ℕ)
    (hn : B+2≤(n:ℝ)*(δ/2)) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ y₁ y₂ x : ℝ),
      1≤T → T^δ≤Δ → Δ^2≤T → 0<y₁ → 0<y₂ → 0<x → x<T →
      ‖AdmissibleShortZeroCoshTransform.jet χ l m T Δ y₁ y₂ x‖≤C*T^(-B) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortZeroCoshTransform.exists_geometric_bound n l m
  refine ⟨C*(3^n+1),by positivity,?_⟩
  intro q χ T Δ y₁ y₂ x hT hΔ hDT hy₁ hy₂ hx hxT
  have hT0 : 0<T := by linarith
  have hxD : x≤Δ*T^(1-δ) := by
    apply hxT.le.trans
    calc
      T=T^δ*T^(1-δ) := by rw [←Real.rpow_add hT0];simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hΔ (Real.rpow_nonneg hT0.le _)
  obtain ⟨hH,hHD,hxH⟩ := ShortSmallScale.power_scale_hypotheses hδ le_rfl hT hΔ hxD
  obtain ⟨hR,hR1,_⟩ := ShortSmallScale.scale_geometry hH hHD hDT hx.le hxH
  have hD : 1≤Δ := hH.trans hHD
  have hDT' : Δ≤T := by nlinarith
  have hrem := ShortSmallScale.scale_remainder n hH hHD hDT hx.le hxH
  have hbound := hc χ T Δ y₁ y₂ x (T^(δ/2)/Δ) hD hDT hy₁ hy₂ hR hR1
  rw [abs_of_pos hx] at hbound
  calc
    _ ≤ C*Δ*T*((3^n+1)/(T^(δ/2))^n) := hbound.trans (mul_le_mul_of_nonneg_left hrem (by positivity))
    _ ≤ C*T^2*((3^n+1)/(T^(δ/2))^n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        C*Δ*T≤C*T*T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDT' hC.le) (by linarith)
        _ = C*T^2 := by ring
    _ = (C*(3^n+1))*(T^2/(T^(δ/2))^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ShortSmallScale.power_absorption hT hn) (by positivity)

/-- The same explicit n controls sinh IBP, its true exterior, and the full normalization. -/
lemma exists_sinh_order_bound (δ B : ℝ) (hδ : 0<δ) (n l m : ℕ)
    (hn : B+2≤(n:ℝ)*(δ/2)) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ y₁ y₂ x : ℝ),
      1≤T → T^δ≤Δ → Δ^2≤T → 0<y₁ → 0<y₂ → 0<x → x<T →
      ‖AdmissibleShortZeroSinhTransform.jet χ l m T Δ y₁ y₂ x‖≤C*T^(-B) := by
  obtain ⟨R,hR,hR1,hcosh⟩ := ShortSinhReciprocal.exists_radius
  obtain ⟨C,hC,hc⟩ := AdmissibleShortZeroSinhTransform.exists_geometric_bound n l m hR hR1 hcosh
  refine ⟨C*(1+1/R^n),by positivity,?_⟩
  intro q χ T Δ y₁ y₂ x hT hΔ hDT hy₁ hy₂ hx hxT
  have hH : 1≤T^δ := Real.one_le_rpow hT hδ.le
  have hD : 1≤Δ := hH.trans hΔ
  have hDT' : Δ≤T := by nlinarith
  have hrem := ShortSinhScale.remainder n hH hΔ hDT hR
  have hbound := hc χ T Δ y₁ y₂ x hD hDT hy₁ hy₂ (by rw [abs_of_pos hx];exact Or.inl hxT)
  have hn' : B+2≤(n:ℝ)*((2*δ)/2) := by
    have hn0 : (0:ℝ)≤n := Nat.cast_nonneg n
    nlinarith
  have hp : T^2/(T^δ)^n≤T^(-B) := by
    simpa only [show (2*δ)/2=δ by ring] using ShortSmallScale.power_absorption hT hn'
  calc
    _ ≤ C*Δ*T*((1+1/R^n)/(T^δ)^n) := hbound.trans (mul_le_mul_of_nonneg_left hrem (by positivity))
    _ ≤ C*T^2*((1+1/R^n)/(T^δ)^n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        C*Δ*T≤C*T*T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDT' hC.le) (by linarith)
        _ = C*T^2 := by ring
    _ = (C*(1+1/R^n))*(T^2/(T^δ)^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

/-- One fixed order and constant work for both original signs and all positive x<T. -/
theorem exists_jet_bound (δ B : ℝ) (hδ : 0<δ) (l m : ℕ) :
    ∃n : ℕ,B+2≤(n:ℝ)*(δ/2) ∧ ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ y₁ y₂ x : ℝ),
      1≤T → T^δ≤Δ → Δ^2≤T → 0<y₁ → 0<y₂ → 0<x → x<T →
      ‖jet χ b l m T Δ y₁ y₂ x‖≤C*T^(-B) := by
  obtain ⟨n,hn⟩ := ShortSmallScale.exists_order δ B hδ
  obtain ⟨C,hC,hc⟩ := exists_cosh_order_bound δ B hδ n l m hn
  obtain ⟨D,hD,hd⟩ := exists_sinh_order_bound δ B hδ n l m hn
  refine ⟨n,hn,C+D,by positivity,?_⟩
  intro q χ b T Δ y₁ y₂ x hT hΔ hDT hy₁ hy₂ hx hxT
  cases b
  · exact (hc χ T Δ y₁ y₂ x hT hΔ hDT hy₁ hy₂ hx hxT).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (hd χ T Δ y₁ y₂ x hT hΔ hDT hy₁ hy₂ hx hxT).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma zero_eq_actual {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool){T Δ y₁ y₂ x : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hy₁ : 0<y₁)(hy₂ : 0<y₂)(hx : 0<x) :
    jet χ b 0 0 T Δ y₁ y₂ x=AdmissibleShortTransform.transform χ b T Δ y₁ y₂ x := by
  cases b
  · exact AdmissibleShortZeroCoshTransform.zero_eq_actual χ hΔ hDT hy₁ hy₂ hx
  · exact AdmissibleShortZeroSinhTransform.zero_eq_actual χ hΔ hDT hy₁ hy₂ hx

/-- Scalar bound for the original AFE/Bessel transform, uniform as x approaches zero. -/
theorem exists_bound (δ B : ℝ) (hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ y₁ y₂ x : ℝ),
      1≤T → T^δ≤Δ → Δ^2≤T → 0<y₁ → 0<y₂ → 0<x → x<T →
      ‖AdmissibleShortTransform.transform χ b T Δ y₁ y₂ x‖≤C*T^(-B) := by
  obtain ⟨n,hn,C,hC,hc⟩ := exists_jet_bound δ B hδ 0 0
  refine ⟨C,hC,?_⟩
  intro q χ b T Δ y₁ y₂ x hT hΔ hDT hy₁ hy₂ hx hxT
  have hD : 1≤Δ := (Real.one_le_rpow hT hδ.le).trans hΔ
  rw [←zero_eq_actual χ b hD (by nlinarith) hy₁ hy₂ hx]
  exact hc χ b T Δ y₁ y₂ x hT hΔ hDT hy₁ hy₂ hx hxT

end DirichletWeylBound.AdmissibleShortSmallXTransform
