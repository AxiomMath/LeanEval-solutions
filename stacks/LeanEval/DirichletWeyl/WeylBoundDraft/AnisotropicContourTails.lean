module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalRectangle

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicContourTails
open Complex MeasureTheory Set AnisotropicContourRectangle VerticalContour

/-- The actual transverse tail; it is not declared negligible. -/
def tail (G : ℂ → ℂ) (a R : ℝ) : ℂ :=
  ∫t in (Icc (-R) R)ᶜ,G ((a:ℂ)+(t:ℂ)*I)

lemma full_eq_finite_add_tail (G : ℂ → ℂ) (a R : ℝ) (hR : 0≤R)
    (hi : Integrable (fun t : ℝ=>G ((a:ℂ)+(t:ℂ)*I))) :
    verticalIntegral G a=vertical G a R+tail G a R := by
  have h := integral_add_compl (s:=Icc (-R) R) measurableSet_Icc hi
  rw [vertical,intervalIntegral.integral_of_le (by linarith),←integral_Icc_eq_integral_Ioc]
  exact h.symm

/-- Exact full-coordinate shift through a finite pole-free rectangle. All exterior
contributions, including any poles beyond that rectangle, remain in the two actual tails. -/
theorem full_shift (G : ℂ → ℂ) (a b R : ℝ) (hR : 0≤R)
    (hG : DifferentiableOn ℂ G (rectangle a b R))
    (ha : Integrable (fun t : ℝ=>G ((a:ℂ)+(t:ℂ)*I)))
    (hb : Integrable (fun t : ℝ=>G ((b:ℂ)+(t:ℂ)*I))) :
    verticalIntegral G b=verticalIntegral G a+
      I*(horizontalIntegral G a b (-R)-horizontalIntegral G a b R)+tail G b R-tail G a R := by
  rw [full_eq_finite_add_tail G a R hR ha,full_eq_finite_add_tail G b R hR hb,
    vertical_eq_add_edges G a b R hG]
  ring

/-- The exact boundary/tail error has a direct quantitative norm bound. -/
theorem norm_difference_le (G : ℂ → ℂ) (a b R : ℝ) (hR : 0≤R)
    (hG : DifferentiableOn ℂ G (rectangle a b R))
    (ha : Integrable (fun t : ℝ=>G ((a:ℂ)+(t:ℂ)*I)))
    (hb : Integrable (fun t : ℝ=>G ((b:ℂ)+(t:ℂ)*I))) (Bminus Bplus : ℝ)
    (hminus : ∀x∈uIcc a b,‖G ((x:ℂ)+(-R:ℝ)*I)‖≤Bminus)
    (hplus : ∀x∈uIcc a b,‖G ((x:ℂ)+(R:ℂ)*I)‖≤Bplus) :
    ‖verticalIntegral G b-verticalIntegral G a‖≤
      (Bminus+Bplus)*|b-a|+‖tail G b R‖+‖tail G a R‖ := by
  have he : verticalIntegral G b-verticalIntegral G a=
      (vertical G b R-vertical G a R)+tail G b R-tail G a R := by
    rw [full_eq_finite_add_tail G a R hR ha,full_eq_finite_add_tail G b R hR hb]
    ring
  rw [he]
  calc
    _ ≤ ‖(vertical G b R-vertical G a R)+tail G b R‖+‖tail G a R‖ := norm_sub_le _ _
    _ ≤ (‖vertical G b R-vertical G a R‖+‖tail G b R‖)+‖tail G a R‖ := by gcongr;exact norm_add_le _ _
    _ ≤ _ := by gcongr;exact AnisotropicContourRectangle.norm_difference_le G a b R hG Bminus Bplus hminus hplus

/-- Application to the literal F*q^-iy*dyadic-factor*principal coordinate. The holomorphy
premise concerns F itself; no principal residual estimate is assumed. -/
theorem principal_coordinate_shift {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (L : Fin 4 → ℝ)
    (F : AnisotropicHMellin.Amplitude) (s : Fin 4 → ℂ) (j : Fin 4) {a b R y : ℝ}
    (ha : 1/2<a) (hab : a≤b) (hR : 0≤R) (hy : R < |y|)
    (hs : ∀i,i≠j → 1/2<(s i).re) (him : ∀i,i≠j → |(s i).im|≤R)
    (hF : ∀z∈rectangle a b R,DifferentiableAt ℂ (fun w=>F (Function.update s j w) y) z)
    (hia : Integrable (fun t : ℝ=>AnisotropicPrincipalRectangle.coordinate χ L F s j y ((a:ℂ)+(t:ℂ)*I)))
    (hib : Integrable (fun t : ℝ=>AnisotropicPrincipalRectangle.coordinate χ L F s j y ((b:ℂ)+(t:ℂ)*I))) :
    verticalIntegral (AnisotropicPrincipalRectangle.coordinate χ L F s j y) b=
      verticalIntegral (AnisotropicPrincipalRectangle.coordinate χ L F s j y) a+
      I*(horizontalIntegral (AnisotropicPrincipalRectangle.coordinate χ L F s j y) a b (-R)-
        horizontalIntegral (AnisotropicPrincipalRectangle.coordinate χ L F s j y) a b R)+
      tail (AnisotropicPrincipalRectangle.coordinate χ L F s j y) b R-
      tail (AnisotropicPrincipalRectangle.coordinate χ L F s j y) a R :=
  full_shift _ a b R hR
    (AnisotropicPrincipalRectangle.differentiableOn_coordinate hq χ hχ L F s j ha hab hR hy hs him hF) hia hib

end DirichletWeylBound.AnisotropicContourTails
