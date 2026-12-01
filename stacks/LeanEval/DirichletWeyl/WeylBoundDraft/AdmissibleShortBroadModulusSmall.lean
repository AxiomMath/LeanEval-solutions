module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadModulusBoundary
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSmallXCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSmallXTerm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortBroadModulusSmall
open Real AdmissibleShortFiniteRestriction AdmissibleShortBroadModulusBoundary

/-- The literal broad modulus annulus is deep in the small physical-X range for every
original retained dyadic scale. This applies also to the full Fourier zero strata. -/
lemma argument_lt_one {q : ℕ} [NeZero q] {T : ℝ} {M r : ℕ} {v : DyadicTailSummation.Index}
    (hQ : 2≤(q:ℝ)*T) (hv : v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T))
    (hr : mask q T M r≠0) : NormalizedMinusEstimate.argumentScale v.2 ((q*(r+1):ℕ):ℝ)<1 := by
  have hL : 5≤modulusOrder M := by
    unfold modulusOrder ShortModulusScalar.cutoffExponent
    push_cast
    have hM : (0:ℝ)≤M := Nat.cast_nonneg M
    linarith
  have hl := lower (by linarith : 0≤(q:ℝ)*T) hr
  have hpow : ((q:ℝ)*T)^5≤((q:ℝ)*T)^modulusOrder M := by
    rw [←Real.rpow_natCast ((q:ℝ)*T) 5]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hL
  have hc : 0<((q*(r+1):ℕ):ℝ) := by exact_mod_cast NeZero.pos (q*(r+1))
  unfold NormalizedMinusEstimate.argumentScale
  rw [div_lt_one hc]
  exact ((AdmissibleShortSmallXCount.volume_bound hQ hv).trans hpow).trans_lt
    (by simpa only [modulusOrder,Real.rpow_natCast] using hl)

/-- Actual original normalized Poisson terms at every integer frequency, including zeros,
with the broad-minus-original mask and exact retained d-coefficient. -/
theorem exists_term_bound (δ B : ℝ) (hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ),
      64*Real.pi≤T → T^δ≤Δ → Δ^2≤T → 2≤(q:ℝ)*T →
      ∀(b : Bool)(r : ℕ)(v : DyadicTailSummation.Index),v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
      ∀m : Fin 3→ℤ,‖(mask q T M r:ℂ)*AdmissibleShortHFullFamily.coefficient q v*
        AdmissibleShortDyadicPoisson.term (r:=r+1) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m‖≤
          ‖AdmissibleShortHFullFamily.coefficient q v‖*(C*((q:ℝ)*T)^5*T^(-B)) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSmallXTerm.exists_term_bound δ B hδ
  refine ⟨C,hC,?_⟩
  intro q iq χ T Δ M hT hΔ hDT hQ b r v hv m
  have hT0 : 0<T := lt_of_lt_of_le (by positivity : 0<64*Real.pi) hT
  by_cases hr : mask q T M r=0
  · simp only [hr,Complex.ofReal_zero,zero_mul,norm_zero];positivity
  · have hX := argument_lt_one hQ hv hr
    have h := hb q (r+1) χ b T Δ ((v.1+1:ℕ):ℝ) v.2 hT hΔ hDT (by positivity) (by linarith) m
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ 1*‖AdmissibleShortHFullFamily.coefficient q v‖*(C*Real.sqrt (NormalizedMinusEstimate.volumeScale v.2)*T^(-B)) := by
        gcongr
        exact abs_mask_le q T M r
      _ ≤ _ := by
        rw [one_mul]
        gcongr
        exact AdmissibleShortSmallXCount.volume_bound hQ hv

end DirichletWeylBound.AdmissibleShortBroadModulusSmall
