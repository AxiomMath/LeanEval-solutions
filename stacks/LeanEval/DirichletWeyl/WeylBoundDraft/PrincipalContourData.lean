module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalMixedIntegrable

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.PrincipalContourData
open ProductMellin AnisotropicHMellin AnisotropicPrincipalCoordinate
open AnisotropicPrincipalErrorWeight AnisotropicPrincipalErrorIntegral PrincipalContourRadial

/-- A compact-contour radial bound and actual coordinate holomorphy construct every
field of the principal-error data, including literal edge and scalar mass integrability. -/
theorem data {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (L : Fin 4→ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (c R B Y : ℝ) (N : ℕ) (hc : 0<c) (hc2 : c<1/2) (hR : 1≤R) (hB : 0≤B) (hY : 0≤Y)
    (hF : ∀ρ,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    (hhol : ∀s y j,DifferentiableAt ℂ (fun w=>F (Function.update s j w) y) (s j))
    (hb : ∀ρ,(∀i,ρ i∈Icc (1-c) (1+c))→∀t : Space,∀y : ℝ,
      (1+‖t‖)^(14+N)*‖F (verticalLine ρ t) y‖≤B) :
    AnisotropicPrincipalErrorData.Data χ L F c R 1 Y
      (horizontal L c R B N) (horizontal L c R B N) := by
  have hRp : 0<R := by linarith
  have hfull (ρ : Fin 4→ℝ) (hρ : ∀i,ρ i∈Icc (1-c) (1+c)) (y : ℝ) :=
    (full_weight L hL F c B N hB ρ hρ (hF ρ) (hb ρ hρ) y).1
  have hvert (σ : Fin 4→ℝ) (hσ : ∀i,σ i∈Icc (1-c) (1+c)) (j : Fin 4)
      (u : Fin 3→ℝ) (a y : ℝ) (ha : a∈Icc (1-c) (1+c)) :
      Integrable (AnisotropicCoordinateEnvelope.verticalWeight L F σ j u a y) := by
    have hr := PrincipalWeightRegularity.lower_radial (by omega : 14≤14+N)
      (fun t=>hb _ (update_mem σ hσ j a ha) t y)
    have h := (CoordinatePrincipalRadial.vertical_mass L hL F (1-c) (1+c) (Function.update σ j a)
      (update_mem σ hσ j a ha) j u 1 y B 0 (by norm_num) hB
      ((hF _).comp (continuous_id.prodMk continuous_const)) (by simpa using hr)
      univ MeasurableSet.univ (by intro r _;linarith [norm_nonneg (CoordinateIntegral.insert j r u)])).1
    unfold AnisotropicCoordinateEnvelope.verticalWeight
    simpa only [IntegrableOn,Measure.restrict_univ] using h
  refine ⟨hL,hRp.le,by norm_num,?_,?_,?_,(PrincipalContourMass.integral_bound L hL F c R B Y N hc hR hB hY hF hb).1⟩
  · intro y _ _ _ s _ j
    exact hhol s y j
  · intro y _ _ _ k _
    exact PrincipalMixedIntegrable.integrable hq χ hχ hc hc2 L hL F _ (line_mixed c k) (hF _)
      y (hfull _ (mixed_mem hc.le k) y)
  · intro y _
    refine ⟨(fun j u=>horizontal_nonneg L hL c R B N hRp.le hB j y u),
      (fun j u=>horizontal_nonneg L hL c R B N hRp.le hB j y u),?_,?_,?_,?_⟩
    · intro _ j u
      exact ⟨hvert _ (mixed_mem hc.le j.val) j u (1-c) y ⟨le_rfl,by linarith⟩,
        hvert _ (mixed_mem hc.le j.val) j u (1+c) y ⟨by linarith,le_rfl⟩⟩
    · intro _ j u _ x hx
      exact ⟨boundary L hL F c R B N hRp _ (mixed_mem hc.le j.val) hb j u (-R) x y
          (by rw [abs_neg,abs_of_pos hRp]) hx,
        boundary L hL F c R B N hRp _ (mixed_mem hc.le j.val) hb j u R x y (by rw [abs_of_pos hRp]) hx⟩
    · intro hy j
      exact (PrincipalContourEdges.integrable_bound L hL F c R B N hc hR hB hF hb y hy j).1
    · intro _
      exact ⟨hfull _ (fun _=>⟨by linarith,le_rfl⟩) y,hfull _ (fun _=>⟨le_rfl,by linarith⟩) y⟩

end DirichletWeylBound.PrincipalContourData
