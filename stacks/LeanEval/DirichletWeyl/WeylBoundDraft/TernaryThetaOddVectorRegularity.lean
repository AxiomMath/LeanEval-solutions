module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddVectorRegularity
open UpperHalfPlane Set Filter TernaryThetaOddDiscriminant TernaryThetaOddVectorKernel
open TernaryThetaOddSchwartz TernaryThetaMajorant TernaryThetaPartialDerivatives
open TernaryThetaOddVectorBounds

lemma continuous_negative (w : Fin 3→ℝ) : Continuous (fun z : ℍ=>negative z w) := by
  simp only [negative_formula]
  fun_prop (disch := intro z; exact z.im_pos.ne')

lemma continuous_term (N : ℕ) (r : Residues N) (w : Fin 3→ℤ) :
    Continuous (fun p : ℍ×ℍ=>term N r p.1 p.2 w) := by
  have hR : Continuous (fun p : ℍ×ℍ=>majorant p.1 (point N r w)) :=
    TernaryThetaCoercivity.continuous_majorant.comp
      (f:=fun p : ℍ×ℍ=>(p.1,point N r w)) (continuous_fst.prodMk continuous_const)
  have hu : Continuous (fun p : ℍ×ℍ=>p.2.re) := UpperHalfPlane.continuous_re.comp continuous_snd
  have hv : Continuous (fun p : ℍ×ℍ=>p.2.im) := UpperHalfPlane.continuous_im.comp continuous_snd
  have hn : Continuous (fun p : ℍ×ℍ=>(negative p.1 (point N r w):ℂ)) := Complex.continuous_ofReal.comp ((continuous_negative (point N r w)).comp continuous_fst)
  unfold term
  simp_rw [test_apply]
  unfold scalarTerm vFactor
  exact hn.mul (Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp hu)).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul hR)).mul
        (Complex.continuous_ofReal.comp hv))))

lemma continuousOn_raw (N : ℕ) [NeZero N] (r : Residues N)
    {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    ContinuousOn (fun p : ℍ×ℍ=>raw N r p.1 p.2) {p|p.1∈K ∧ δ≤p.2.im} := by
  obtain ⟨b,hb,h⟩ := uniform_bound N r hK hδ
  exact continuousOn_tsum (fun w=>(continuous_term N r w).continuousOn) hb
    (fun w p hp=>h p.1 hp.1 p.2 hp.2 w)

lemma continuous_raw (N : ℕ) [NeZero N] (r : Residues N) :
    Continuous (fun p : ℍ×ℍ=>raw N r p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨K,hK,hKp⟩ := exists_compact_mem_nhds p.1
  have hδ : 0<p.2.im/2 := by positivity
  apply (continuousOn_raw N r hK hδ).continuousAt
  have hz : {x : ℍ×ℍ|x.1∈K}∈nhds p := continuous_fst.continuousAt.preimage_mem_nhds hKp
  have hτ : {x : ℍ×ℍ|p.2.im/2≤x.2.im}∈nhds p :=
    (UpperHalfPlane.continuous_im.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Ici_mem_nhds (by change p.2.im/2<p.2.im;linarith [p.2.im_pos]))
  exact inter_mem hz hτ

lemma continuous_normalized (N : ℕ) [NeZero N] (r : Residues N) :
    Continuous (fun p : ℍ×ℍ=>normalized N r p.1 p.2) := by
  unfold normalized
  apply Continuous.mul _ (continuous_raw N r)
  apply Complex.continuous_ofReal.comp
  exact ((UpperHalfPlane.continuous_im.comp continuous_snd).rpow_const
    (fun p=>Or.inl p.2.im_pos.ne'))

lemma continuous_componentMass (N : ℕ) [NeZero N] :
    Continuous (fun p : ℍ×ℍ=>TernaryThetaOddVectorMass.componentMass N p.1 p.2) := by
  unfold TernaryThetaOddVectorMass.componentMass
  apply continuous_finsetSum
  intro r _
  exact (continuous_normalized N r).norm.pow 2

lemma continuous_peterssonMass (N : ℕ) [NeZero N] :
    Continuous (fun p : ℍ×ℍ=>TernaryThetaOddVectorMass.peterssonMass N p.1 p.2) := by
  unfold TernaryThetaOddVectorMass.peterssonMass
  apply (continuous_componentMass N).div
    ((UpperHalfPlane.continuous_im.comp continuous_snd).sqrt)
  intro p
  exact (Real.sqrt_pos.mpr p.2.im_pos).ne'

end DirichletWeylBound.TernaryThetaOddVectorRegularity
