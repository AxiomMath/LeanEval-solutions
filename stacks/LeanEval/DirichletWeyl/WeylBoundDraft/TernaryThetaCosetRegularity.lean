module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaInvariant

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaCosetRegularity
open UpperHalfPlane TernaryThetaCosetKernel TernaryThetaCosetArithmetic TernaryThetaDiscriminant
open TernaryThetaPartialDerivatives TernaryThetaMajorant Set Filter

lemma continuous_term (N : ℕ) (r : Residues N) (w : Fin 3→ℤ) :
    Continuous (fun p : ℍ×ℍ => term N r p.1 p.2 w) := by
  have hR : Continuous (fun p : ℍ×ℍ => majorant p.1 (point N r w)) :=
    TernaryThetaCoercivity.continuous_majorant.comp (f:=fun p : ℍ×ℍ => (p.1,point N r w))
      (continuous_fst.prodMk continuous_const)
  have hu : Continuous (fun p : ℍ×ℍ => p.2.re) := UpperHalfPlane.continuous_re.comp continuous_snd
  have hv : Continuous (fun p : ℍ×ℍ => p.2.im) := UpperHalfPlane.continuous_im.comp continuous_snd
  unfold term scalarTerm vFactor
  exact Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp hu)).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul hR)).mul (Complex.continuous_ofReal.comp hv)))

lemma continuousOn_raw (N : ℕ) [NeZero N] (r : Residues N)
    {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    ContinuousOn (fun p : ℍ×ℍ => raw N r p.1 p.2) {p | p.1∈K ∧ δ≤p.2.im} := by
  obtain ⟨b,hb,h⟩ := uniform_bound N r hK hδ
  exact continuousOn_tsum (fun w => (continuous_term N r w).continuousOn) hb
    (fun w p hp => h p.1 hp.1 p.2 hp.2 w)

lemma continuous_raw (N : ℕ) [NeZero N] (r : Residues N) :
    Continuous (fun p : ℍ×ℍ => raw N r p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨K,hK,hKp⟩ := exists_compact_mem_nhds p.1
  have hδ : 0<p.2.im/2 := by positivity
  apply (continuousOn_raw N r hK hδ).continuousAt
  have hz : {x : ℍ×ℍ | x.1∈K}∈nhds p := continuous_fst.continuousAt.preimage_mem_nhds hKp
  have hτ : {x : ℍ×ℍ | p.2.im/2≤x.2.im}∈nhds p :=
    (UpperHalfPlane.continuous_im.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Ici_mem_nhds (by change p.2.im/2<p.2.im;linarith [p.2.im_pos]))
  exact inter_mem hz hτ

lemma point_zero (N : ℕ) [NeZero N] (w : Fin 3→ℤ) :
    point N 0 w=TernaryGaussianLattice.real (TernaryThetaLattice.parameter N w).val := by
  rw [point_eq_shift]
  funext i
  fin_cases i <;> simp [realParameter,representative,TernaryThetaDual.parameter,
    TernaryThetaLattice.parameter,TernaryThetaPolar.embed,TernaryGaussianLattice.real]

lemma term_zero (N : ℕ) [NeZero N] (z τ : ℍ) (w : Fin 3→ℤ) :
    term N 0 z τ w=TernaryThetaKernel.term z τ (TernaryThetaLattice.parameter N w) := by
  rw [term,point_zero,scalarTerm_eq_term]

/-- The zero coset is literally the original lattice theta kernel, by its genuine lattice bijection. -/
lemma raw_zero (N : ℕ) [NeZero N] (z τ : ℍ) : raw N 0 z τ=TernaryThetaKernel.raw N z τ := by
  unfold raw TernaryThetaKernel.raw
  simp_rw [term_zero]
  exact (TernaryThetaLattice.tripleEquiv N).tsum_eq _

lemma normalized_zero (N : ℕ) [NeZero N] (z τ : ℍ) :
    normalized N 0 z τ=TernaryThetaInvariant.normalized N z τ := by
  rw [normalized,raw_zero]
  rfl

end DirichletWeylBound.TernaryThetaCosetRegularity
