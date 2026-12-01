module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularEvenKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularEvenRegularity
open UpperHalfPlane Set Filter TernaryThetaRectangularDiscriminant TernaryThetaRectangularEvenKernel
open TernaryThetaRectangularVectorKernel (point)
open TernaryThetaMajorant TernaryThetaPartialDerivatives

lemma norm_term (M N : ℕ) (r : Residues M N) (z τ : ℍ) (w : Fin 3→ℤ) :
    ‖term M N r z τ w‖=Real.exp (-(2*Real.pi*τ.im)*majorant z (point M N r w)) := by
  rw [term,TernaryThetaSchwartz.gaussian_apply]
  simp [scalarTerm,uFactor,vFactor,Complex.norm_exp]
  ring

lemma continuous_term (M N : ℕ) (r : Residues M N) (w : Fin 3→ℤ) :
    Continuous (fun p : ℍ×ℍ=>term M N r p.1 p.2 w) := by
  have hR : Continuous (fun p : ℍ×ℍ=>majorant p.1 (point M N r w)) :=
    TernaryThetaCoercivity.continuous_majorant.comp
      (f:=fun p : ℍ×ℍ=>(p.1,point M N r w)) (continuous_fst.prodMk continuous_const)
  have hu : Continuous (fun p : ℍ×ℍ=>p.2.re) := UpperHalfPlane.continuous_re.comp continuous_snd
  have hv : Continuous (fun p : ℍ×ℍ=>p.2.im) := UpperHalfPlane.continuous_im.comp continuous_snd
  unfold term
  simp_rw [TernaryThetaSchwartz.gaussian_apply]
  unfold scalarTerm vFactor
  exact Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp hu)).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul hR)).mul
        (Complex.continuous_ofReal.comp hv)))

lemma uniform_bound (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N)
    {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    ∃b : (Fin 3→ℤ)→ℝ,Summable b ∧ ∀z∈K,∀τ : ℍ,δ≤τ.im → ∀w,‖term M N r z τ w‖≤b w := by
  obtain ⟨c,hc,hcl⟩ := TernaryThetaCoercivity.compact_lower hK
  let a := 2*Real.pi*δ*c
  have ha : 0<a := by dsimp [a];positivity
  refine ⟨(fun w=>Real.exp (-a*‖point M N r w‖^2)),
    TernaryThetaRectangularVectorBounds.summable_point_gaussian M N r ha,?_⟩
  intro z hz τ hτ w
  rw [norm_term]
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_left (hcl z hz (point M N r w))
    (show 0≤2*Real.pi*δ by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hτ (show 0≤2*Real.pi by positivity)) (nonneg z (point M N r w))
  dsimp [a]
  nlinarith

lemma continuousOn_raw (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N)
    {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    ContinuousOn (fun p : ℍ×ℍ=>raw M N r p.1 p.2) {p|p.1∈K ∧ δ≤p.2.im} := by
  obtain ⟨b,hb,h⟩ := uniform_bound M N r hK hδ
  exact continuousOn_tsum (fun w=>(continuous_term M N r w).continuousOn) hb
    (fun w p hp=>h p.1 hp.1 p.2 hp.2 w)

lemma continuous_raw (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) :
    Continuous (fun p : ℍ×ℍ=>raw M N r p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨K,hK,hKp⟩ := exists_compact_mem_nhds p.1
  have hδ : 0<p.2.im/2 := by positivity
  apply (continuousOn_raw M N r hK hδ).continuousAt
  have hz : {x : ℍ×ℍ|x.1∈K}∈nhds p := continuous_fst.continuousAt.preimage_mem_nhds hKp
  have hτ : {x : ℍ×ℍ|p.2.im/2≤x.2.im}∈nhds p :=
    (UpperHalfPlane.continuous_im.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Ici_mem_nhds (by change p.2.im/2<p.2.im;linarith [p.2.im_pos]))
  exact inter_mem hz hτ

lemma continuous_normalized (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) :
    Continuous (fun p : ℍ×ℍ=>normalized M N r p.1 p.2) := by
  unfold normalized
  exact (Complex.continuous_ofReal.comp ((UpperHalfPlane.continuous_im.comp continuous_snd).sqrt)).mul
    (continuous_raw M N r)

end DirichletWeylBound.TernaryThetaRectangularEvenRegularity
