module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLIntegrableSynthesis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLRangeSynthesis
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry

/-- Weak synthesis identification needs only genuine mixed integrability against the chosen test. -/
theorem pairing (g : core) (h : Positive→ℂ)
    (hi : Integrable (fun p : Positive×Positive =>
      starRingEnd ℂ (g.val p.2)*(h p.1*BesselK.K (I*(p.1:ℝ)) p.2)) (spectral.prod spatial))
    (H : Hspec) (hH : (H : Positive→ℂ)=ᵐ[spectral] h) :
    inner ℂ (toLp spatial g) (embedding H)=
      ∫x:Positive,starRingEnd ℂ (g.val x)*KLIntegrableSynthesis.raw h x ∂spatial := by
  have hadj := embedding.toContinuousLinearMap.adjoint_inner_left H (toLp spatial g)
  change inner ℂ (forward (toLp spatial g)) H=inner ℂ (toLp spatial g) (embedding H) at hadj
  rw [←hadj,L2.inner_def]
  calc
    (∫t:Positive,inner ℂ (forward (toLp spatial g) t) (H t) ∂spectral)=
        ∫t:Positive,∫x:Positive,starRingEnd ℂ (g.val x)*(h t*BesselK.K (I*(t:ℝ)) x) ∂spatial ∂spectral := by
      apply integral_congr_ae
      filter_upwards [KLHilbertAdjoint.forward_ae g,hH] with t ht hh
      rw [ht,hh,RCLike.inner_apply,KLCompactForward.raw,←integral_conj,←integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      dsimp only
      rw [map_mul,KLSpatialKernel.real_K]
      ring
    _ = ∫x:Positive,∫t:Positive,starRingEnd ℂ (g.val x)*(h t*BesselK.K (I*(t:ℝ)) x) ∂spectral ∂spatial :=
      integral_integral_swap hi
    _ = _ := by simp only [integral_const_mul,KLIntegrableSynthesis.raw]

/-- An actual L2 synthesis representative belongs to the isometric range. No spectral L1 premise. -/
theorem embedding_eq (h : Positive→ℂ) (H : Hspec) (hH : (H : Positive→ℂ)=ᵐ[spectral] h)
    (F : Hspace) (hF : (F : Positive→ℂ)=ᵐ[spatial] KLIntegrableSynthesis.raw h)
    (hi : ∀g : core,Integrable (fun p : Positive×Positive =>
      starRingEnd ℂ (g.val p.2)*(h p.1*BesselK.K (I*(p.1:ℝ)) p.2)) (spectral.prod spatial)) :
    embedding H=F := by
  have hp (g : core) : inner ℂ (toLp spatial g) (embedding H)=inner ℂ (toLp spatial g) F := by
    rw [pairing g h (hi g) H hH,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [toLp_ae spatial g,hF] with x hg hx
    rw [hg,hx,RCLike.inner_apply]
    ring
  apply ext_inner_left ℂ
  have he := dense_spatial.equalizer
    (continuous_id.inner continuous_const : Continuous (fun G : Hspace => inner ℂ G (embedding H)))
    (continuous_id.inner continuous_const : Continuous (fun G : Hspace => inner ℂ G F)) (funext hp)
  exact congrFun he

end DirichletWeylBound.KLRangeSynthesis
