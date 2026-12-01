module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactLogMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfileCalculus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactLogMellinBounds
open Complex Real Set MeasureTheory ProductMellin
open scoped ContDiff
variable {d : ℕ}

lemma smooth_weight (ρ : Fin d→ℝ) :
    ContDiff ℝ ∞ (fun z : Space d=>(Real.exp (-∑i,ρ i*z i):ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    (ContDiff.exp (ContDiff.neg (ContDiff.sum (fun i _=>contDiff_const.mul (contDiff_coordinate i)))))

/-- A common finite bound for actual logarithmic jets on one fixed compact support gives
uniform Mellin decay. The constant depends only on the support, real contour and order. -/
theorem exists_bound {K : Set (Space d)} (hK : IsCompact K) (ρ : Fin d→ℝ) (N : ℕ) :
    ∃C : ℝ,0<C ∧ ∀g : Space d→ℂ,ContDiff ℝ ∞ g → Function.support g⊆K →
      ∀B : ℝ,0≤B → (∀j≤N,∀z∈K,‖iteratedFDeriv ℝ j g z‖≤B) → ∀t : Space d,
      (1+‖t‖)^N*‖CompactLogMellin.transform g (verticalLine ρ t)‖≤C*B := by
  obtain ⟨A,hA,ha⟩ := CompactJetBounds.exists_jet_bound (smooth_weight ρ) hK N
  let V : ℝ := (volume K).toReal+1
  refine ⟨(1+2*Real.pi)^N*4^N*(N+1 : ℕ)*(V*(2^N*A)),by dsimp [V];positivity,?_⟩
  intro g hg hs B hB hb t
  have hgc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hK hs
  let f := CompactLogMellin.weighted g ρ
  have hf : ContDiff ℝ ∞ f := CompactLogMellin.contDiff_weighted hg ρ
  have hfc : HasCompactSupport f := CompactLogMellin.compact_weighted hgc ρ
  have hfs : tsupport f⊆K := by
    apply closure_minimal _ hK.isClosed
    intro z hz
    apply hs
    intro he
    exact hz (by simp [f,CompactLogMellin.weighted,he])
  have hmass (j : ℕ) (hj : j≤N) :
      (∫z : Space d,‖iteratedFDeriv ℝ j f z‖)≤V*(2^N*A)*B := by
    have hi : Integrable (fun z : Space d=>‖iteratedFDeriv ℝ j f z‖) :=
      ((hf.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport (hfc.iteratedFDeriv j)).norm
    have hp (z : Space d) (hz : z∈K) : ‖iteratedFDeriv ℝ j f z‖≤2^N*A*B := by
      have hh := FourierProfileCalculus.mul_jet_bound (smooth_weight ρ) hg (by linarith : 0≤A)
        hB (by norm_num : (0:ℝ)≤1) j z
        (fun k hk=>by simpa only [one_pow,mul_one] using ha k (hk.trans hj) z hz)
        (fun k hk=>by simpa only [one_pow,mul_one] using hb k (hk.trans hj) z hz)
      simp only [one_pow,mul_one] at hh
      change ‖iteratedFDeriv ℝ j (fun z : Space d=>(Real.exp (-∑i,ρ i*z i):ℂ)*g z) z‖≤_
      apply hh.trans
      gcongr; first | omega | norm_num
    have hz (z : Space d) (hz : z∉K) : ‖iteratedFDeriv ℝ j f z‖=0 := by
      have he : iteratedFDeriv ℝ j f z=0 := by
        by_contra hn
        exact hz (hfs (support_iteratedFDeriv_subset j hn))
      simp only [he,norm_zero]
    calc
      _ = ∫z in K,‖iteratedFDeriv ℝ j f z‖ := (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
      _ ≤ ∫_z : Space d in K,2^N*A*B := setIntegral_mono_on hi.integrableOn
        (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet hp
      _ = (volume K).toReal*(2^N*A*B) := by rw [setIntegral_const,smul_eq_mul];rfl
      _ ≤ V*(2^N*A*B) := by dsimp [V];gcongr;linarith
      _ = _ := by ring
  have hh := CompactLogMellin.vertical_bound hg hgc ρ N
    (by dsimp [V];positivity : 0≤V*(2^N*A)*B) hmass t
  exact hh.trans_eq (by ring)
end DirichletWeylBound.CompactLogMellinBounds
