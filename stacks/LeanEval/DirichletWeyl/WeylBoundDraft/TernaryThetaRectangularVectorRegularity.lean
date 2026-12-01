module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularVectorRegularity
open UpperHalfPlane Set Filter TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorKernel
open TernaryThetaOddSchwartz TernaryThetaMajorant TernaryThetaPartialDerivatives
open TernaryThetaRectangularVectorBounds

lemma continuous_negative (w : Fin 3→ℝ) : Continuous (fun z : ℍ=>negative z w) := by
  simp only [negative_formula]
  fun_prop (disch := intro z; exact z.im_pos.ne')

lemma continuous_term (M N : ℕ) (r : Residues M N) (w : Fin 3→ℤ) :
    Continuous (fun p : ℍ×ℍ=>term M N r p.1 p.2 w) := by
  have hR : Continuous (fun p : ℍ×ℍ=>majorant p.1 (point M N r w)) :=
    TernaryThetaCoercivity.continuous_majorant.comp
      (f:=fun p : ℍ×ℍ=>(p.1,point M N r w)) (continuous_fst.prodMk continuous_const)
  have hu : Continuous (fun p : ℍ×ℍ=>p.2.re) := UpperHalfPlane.continuous_re.comp continuous_snd
  have hv : Continuous (fun p : ℍ×ℍ=>p.2.im) := UpperHalfPlane.continuous_im.comp continuous_snd
  have hn : Continuous (fun p : ℍ×ℍ=>(negative p.1 (point M N r w):ℂ)) := Complex.continuous_ofReal.comp ((continuous_negative (point M N r w)).comp continuous_fst)
  unfold term
  simp_rw [test_apply]
  unfold scalarTerm vFactor
  exact hn.mul (Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp hu)).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul hR)).mul
        (Complex.continuous_ofReal.comp hv))))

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
  apply Continuous.mul _ (continuous_raw M N r)
  apply Complex.continuous_ofReal.comp
  exact ((UpperHalfPlane.continuous_im.comp continuous_snd).rpow_const
    (fun p=>Or.inl p.2.im_pos.ne'))

lemma continuous_componentMass (M N : ℕ) [NeZero M] [NeZero N] :
    Continuous (fun p : ℍ×ℍ=>TernaryThetaRectangularVectorMass.componentMass M N p.1 p.2) := by
  unfold TernaryThetaRectangularVectorMass.componentMass
  apply continuous_finsetSum
  intro r _
  exact (continuous_normalized M N r).norm.pow 2

lemma continuous_peterssonMass (M N : ℕ) [NeZero M] [NeZero N] :
    Continuous (fun p : ℍ×ℍ=>TernaryThetaRectangularVectorMass.peterssonMass M N p.1 p.2) := by
  unfold TernaryThetaRectangularVectorMass.peterssonMass
  apply (continuous_componentMass M N).div
    ((UpperHalfPlane.continuous_im.comp continuous_snd).sqrt)
  intro p
  exact (Real.sqrt_pos.mpr p.2.im_pos).ne'

end DirichletWeylBound.TernaryThetaRectangularVectorRegularity
