module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHCompact
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinScaling

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PositiveLogProfileTransport
open Complex Real Set MeasureTheory Filter ProductMellin
open AdmissibleShortRetainedHCompact
open scoped ContDiff

lemma smooth_logPoint (L : Fin 4→ℝ)(hL : ∀i,0<L i) :
    ContDiffOn ℝ ∞ (logPoint L) positive := by
  apply PiLp.contDiff_toLp.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro i
  exact ((contDiffOn_const.div (contDiff_coordinate i).contDiffOn
    (fun x hx=>(hx i).ne')).log (fun x hx=>(div_pos (hL i) (hx i)).ne'))

/-- Genuine normalized smoothness transports to the same physical function on the positive orthant. -/
lemma smooth_positive (L : Fin 4→ℝ)(hL : ∀i,0<L i){P F : Space 4→ℂ}
    (hF : ContDiff ℝ ∞ F)(he : ∀z,P (BroadLogCutoffFamily.point L z)=F z) :
    ContDiffOn ℝ ∞ P positive := by
  apply (hF.comp_contDiffOn (smooth_logPoint L hL)).congr
  intro x hx
  change P x=F (logPoint L x)
  rw [←he,point_logPoint L hL hx]

/-- A closed positive physical support box upgrades normalized smoothness to global smoothness.
The literal original function is locally zero outside that box. -/
lemma smooth (L : Fin 4→ℝ)(hL : ∀i,0<L i){P F : Space 4→ℂ}
    (hF : ContDiff ℝ ∞ F)(he : ∀z,P (BroadLogCutoffFamily.point L z)=F z)
    {a b : Fin 4→ℝ}(ha : ∀i,0<a i)(hs : Function.support P⊆box a b) :
    ContDiff ℝ ∞ P := by
  have hts : tsupport P⊆box a b := closure_minimal hs (isCompact_box a b).isClosed
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x∈tsupport P
  · have hp : x∈positive := fun i=>(ha i).trans_le (hts hx i).1
    exact (smooth_positive L hL hF he).contDiffAt (JointModulusMellin.isOpen_positive.mem_nhds hp)
  · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    exact notMem_tsupport_iff_eventuallyEq.mp hx

/-- Exact Mellin spectrum of the actual physical profile from its normalized logarithmic identity.
All four dilation factors are retained, without any smoothness or convergence substitution. -/
lemma mellin_eq (L : Fin 4→ℝ)(hL : ∀i,0<L i)(P F : Space 4→ℂ)
    (he : ∀z,P (BroadLogCutoffFamily.point L z)=F z)(s : Fin 4→ℂ) :
    mellin P s=MellinScaling.factor L s*CompactLogMellin.transform F s := by
  let f : Space 4→ℂ := fun x=>P (WithLp.toLp 2 (fun i=>L i*x i))
  have hp : MellinScaling.dilate L f=P := by
    funext x
    change P (WithLp.toLp 2 (fun i=>L i*(x i/L i)))=P x
    congr 1
    ext i
    change L i*(x i/L i)=x i
    field_simp [(hL i).ne']
  have hm : mellin f s=CompactLogMellin.transform F s := by
    rw [mellin_eq_logIntegral,CompactLogMellin.transform]
    apply integral_congr_ae
    filter_upwards [] with z
    congr 1
    exact he z
  have h := MellinScaling.mellin_dilate L hL f s
  rw [hp,hm] at h
  exact h

end DirichletWeylBound.PositiveLogProfileTransport
