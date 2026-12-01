module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactParameterJetMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform
namespace DirichletWeylBound.TriplePhaseParameterJets
open TriplePhaseStationaryGaussian TriplePhaseStationaryMap CompactParameterJetMass

variable {d : ℕ}
abbrev Param (d : ℕ) := EuclideanSpace ℝ (Fin d)

def phase (s u : ℝ) (v : Vector) : ℂ :=
  Complex.exp (I*((2*Real.pi*Real.exp u*quadratic s v : ℝ) : ℂ))

def family (s : ℝ) (F : Param d × Vector → ℂ) (u : ℝ) (p : Param d) : ℂ :=
  ∫ v : Vector, phase s u v * F (p,v)

lemma contDiff_integrand (s u : ℝ) {F : Param d × Vector → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x : Param d × Vector => phase s u x.2 * F x) := by
  have hq : ContDiff ℝ ∞ (fun x : Param d × Vector => 2*Real.pi*Real.exp u*quadratic s x.2) := by
    unfold quadratic
    fun_prop
  exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hq)).cexp).mul hF

lemma contDiff_family (s : ℝ) {F : Param d × Vector → ℂ} (hF : ContDiff ℝ ∞ F)
    {L : Set Vector} (hL : IsCompact L) (hz : ∀ p v, v ∉ L → F (p,v) = 0) :
    ContDiff ℝ ∞ (fun x : ℝ × Param d => family s F x.1 x.2) := by
  unfold family
  refine JointSmoothIntegral.contDiff_integral_uniform_support volume
    (F := fun x : (ℝ × Param d) × Vector => phase s x.1.1 x.2 * F (x.1.2,x.2)) (L := L) ?_ hL ?_
  · have hq : ContDiff ℝ ∞ (fun x : (ℝ × Param d) × Vector =>
        2*Real.pi*Real.exp x.1.1*quadratic s x.2) := by
      unfold quadratic
      fun_prop
    exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hq)).cexp).mul
      (hF.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  · intro x v hv
    simp [hz x.2 v hv]

/-- Every parameter derivative of the actual spatial integral is the integral of its genuine amplitude jet. -/
theorem jet_eq (s u : ℝ) {F : Param d × Vector → ℂ} (hF : ContDiff ℝ ∞ F)
    {K : Set (Param d)} {L : Set Vector} (hK : IsCompact K) (hL : IsCompact L)
    (hz : ∀ x : Param d × Vector, x ∉ K ×ˢ L → F x = 0)
    (n : ℕ) (p : Param d) (m : Fin n → Param d) :
    iteratedFDeriv ℝ n (family s F u) p m =
      TriplePhaseGaussianLogJets.spatial s
        (schwartz hF hL (fun p v hv => hz (p,v) (fun h => hv h.2)) n p m) u := by
  let G : Param d × Vector → ℂ := fun x => phase s u x.2 * F x
  have hG : ContDiff ℝ ∞ G := contDiff_integrand s u hF
  have hGz : ∀ x : Param d × Vector, x ∉ K ×ˢ L → G x = 0 := by
    intro x hx
    simp [G, hz x hx]
  have ht := JointSmoothIntegral.hasFTaylorSeries_integral_compact volume hG hK hL hGz
  change HasFTaylorSeriesUpTo ∞ (family s F u) (fun p k => ∫ v : Vector, jet G k p v) at ht
  rw [← ht.eq_iteratedFDeriv (m := n) (by simp) p]
  have hi : Integrable (jet G n p) := (contDiff_jet hG n p).continuous.integrable_of_hasCompactSupport
    (compact_jet hL (fun p v hv => hGz (p,v) (fun h => hv h.2)) n p)
  rw [ContinuousMultilinearMap.integral_apply hi]
  apply integral_congr_ae
  filter_upwards [] with v
  have he := iteratedFDeriv_const_smul_apply' (x := p) (f := fun p => F (p,v)) (a := phase s u v)
    ((hF.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ ∞))
  change iteratedFDeriv ℝ n (fun p => phase s u v * F (p,v)) p = _ at he
  change (iteratedFDeriv ℝ n (fun p => phase s u v * F (p,v)) p) m = _
  rw [he]
  simp only [smul_apply, smul_eq_mul]
  change phase s u v * jet F n p v m = jet F n p v m * phase s u v
  ring

/-- Spatial logarithmic differentiation after a genuine parameter derivative preserves Gaussian decay. -/
theorem exists_evaluated_mixed_bound (j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (s : ℝ), s^2=1 → ∀ (F : Param d × Vector → ℂ), ContDiff ℝ ∞ F →
    ∀ (K : Set (Param d)) (L : Set Vector), IsCompact K → IsCompact L →
      (∀ x : Param d × Vector, x ∉ K ×ˢ L → F x = 0) →
      ∀ (n : ℕ) (p : Param d) (B : ℝ), 0 ≤ B → (∀ k ≤ 2*j+4, mass F n k p ≤ B) →
      ∀ (m : Fin n → Param d) (X : ℝ), 1 ≤ X →
      ‖iteratedFDeriv ℝ j (fun u => iteratedFDeriv ℝ n (family s F u) p m) (Real.log X)‖ ≤
        C*B*X^(-3/2 : ℝ) * ∏ i, ‖m i‖ := by
  obtain ⟨C,hC,hb⟩ := TriplePhaseGaussianLogJets.exists_spatial_jet_bound j
  refine ⟨C,hC,?_⟩
  intro s hs F hF K L hK hL hz n p B hB hmass m X hX
  have hz' : ∀ p v, v ∉ L → F (p,v) = 0 := fun p v hv => hz (p,v) (fun h => hv h.2)
  have he : (fun u => iteratedFDeriv ℝ n (family s F u) p m) =
      TriplePhaseGaussianLogJets.spatial s (schwartz hF hL hz' n p m) :=
    funext (fun u => jet_eq s u hF hK hL hz n p m)
  rw [he]
  have hm (k : ℕ) (hk : k ≤ 2*j+4) :
      TriplePhaseStationaryMoment.derivativeMass (schwartz hF hL hz' n p m) k ≤ B * ∏ i, ‖m i‖ :=
    (derivativeMass_le hF hL hz' n k p m).trans
      (mul_le_mul_of_nonneg_right (hmass k hk) (by positivity))
  have h := hb s hs (schwartz hF hL hz' n p m) (B * ∏ i, ‖m i‖) (by positivity) hm X hX
  exact h.trans_eq (by ring)

lemma contDiff_parameter_jet (s : ℝ) {F : Param d × Vector → ℂ} (hF : ContDiff ℝ ∞ F)
    {L : Set Vector} (hL : IsCompact L) (hz : ∀ p v, v ∉ L → F (p,v) = 0)
    (n : ℕ) (p : Param d) :
    ContDiff ℝ ∞ (fun u : ℝ => iteratedFDeriv ℝ n (family s F u) p) := by
  have hj : ContDiff ℝ ∞ (fun x : Param d × ℝ => family s F x.2 x.1) :=
    (contDiff_family s hF hL hz).comp (contDiff_snd.prodMk contDiff_fst)
  exact contDiff_fixed_partial_jet hj n p

/-- Full mixed operator-norm jets, with arbitrary parameter order and no stationary-scale loss. -/
theorem exists_mixed_bound (j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (s : ℝ), s^2=1 → ∀ (F : Param d × Vector → ℂ), ContDiff ℝ ∞ F →
    ∀ (K : Set (Param d)) (L : Set Vector), IsCompact K → IsCompact L →
      (∀ x : Param d × Vector, x ∉ K ×ˢ L → F x = 0) →
      ∀ (n : ℕ) (p : Param d) (B : ℝ), 0 ≤ B → (∀ k ≤ 2*j+4, mass F n k p ≤ B) →
      ∀ X : ℝ, 1 ≤ X →
      ‖iteratedFDeriv ℝ j (fun u => iteratedFDeriv ℝ n (family s F u) p) (Real.log X)‖ ≤
        C*B*X^(-3/2 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := exists_evaluated_mixed_bound (d := d) j
  refine ⟨C,hC,?_⟩
  intro s hs F hF K L hK hL hz n p B hB hmass X hX
  have hd := contDiff_parameter_jet s hF hL (fun p v hv => hz (p,v) (fun h => hv h.2)) n p
  have hnonneg : 0 ≤ C*B*X^(-3/2 : ℝ) := by positivity
  apply ContinuousMultilinearMap.opNorm_le_bound hnonneg
  intro w
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Param d) ℂ m
  have he := ev.iteratedFDeriv_comp_left (x := Real.log X) hd.contDiffAt (by simp : (j : ℕ∞ω) ≤ ∞)
  have hew := congrArg (fun T => T w) he
  change (iteratedFDeriv ℝ j (fun u => iteratedFDeriv ℝ n (family s F u) p m) (Real.log X)) w =
    (iteratedFDeriv ℝ j (fun u => iteratedFDeriv ℝ n (family s F u) p) (Real.log X) w) m at hew
  rw [← hew]
  have h := ContinuousMultilinearMap.le_of_opNorm_le (hb s hs F hF K L hK hL hz n p B hB hmass m X hX) w
  exact h.trans_eq (by ring)

end DirichletWeylBound.TriplePhaseParameterJets
