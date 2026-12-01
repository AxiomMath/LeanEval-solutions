module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaLattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCoercivity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryGaussianLattice

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaKernel
open UpperHalfPlane TernaryTraceZero TernaryThetaMajorant TernaryThetaLattice
open TernaryGaussianLattice Set Filter

/-- The actual unnormalized Gaussian summand on the prescribed level lattice. -/
def term {N : ℕ} (z τ : ℍ) (v : Lattice N) : ℂ :=
  Complex.exp (((-(2*Real.pi*τ.im)*majorant z (real v.val) : ℝ) : ℂ)+
    ((2*Real.pi*τ.re*quadratic (real v.val) : ℝ) : ℂ)*Complex.I)

lemma norm_term {N : ℕ} (z τ : ℍ) (v : Lattice N) :
    ‖term z τ v‖=Real.exp (-(2*Real.pi*τ.im)*majorant z (real v.val)) := by
  simp [term,Complex.norm_exp]

/-- Uniform Gaussian decay on a compact z-set and every positive-height τ half-plane. -/
lemma uniform_bound {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    ∃a : ℝ,0<a ∧ ∀(N : ℕ) (z : ℍ),z∈K → ∀(τ : ℍ),δ≤τ.im → ∀v : Lattice N,
      ‖term z τ v‖≤Real.exp (-a*‖real v.val‖^2) := by
  obtain ⟨c,hc,hcK⟩ := TernaryThetaCoercivity.compact_lower hK
  refine ⟨2*Real.pi*δ*c,by positivity,?_⟩
  intro N z hz τ hτ v
  rw [norm_term]
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_left (hcK z hz (real v.val))
    (show 0≤2*Real.pi*δ by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hτ (show 0≤2*Real.pi by positivity))
    (nonneg z (real v.val))
  nlinarith

lemma summable_norm {N : ℕ} (z τ : ℍ) : Summable (fun v : Lattice N => ‖term z τ v‖) := by
  obtain ⟨a,ha,hbound⟩ := uniform_bound (isCompact_singleton (x:=z)) τ.im_pos
  apply ((gaussian ha).comp_injective (i:=fun v : Lattice N => v.val) Subtype.val_injective).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro v
  exact hbound N z (mem_singleton z) τ le_rfl v

lemma summable {N : ℕ} (z τ : ℍ) : Summable (term (N:=N) z τ) :=
  (summable_norm z τ).of_norm

/-- The genuine raw convergent ternary theta kernel; modular normalization is separate. -/
def raw (N : ℕ) (z τ : ℍ) : ℂ := ∑'v : Lattice N,term z τ v

lemma uniform_convergence (N : ℕ) {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    TendstoUniformlyOn
      (fun s : Finset (Lattice N) => fun p : ℍ×ℍ => ∑v∈s,term p.1 p.2 v)
      (fun p => raw N p.1 p.2) atTop {p | p.1∈K ∧ δ≤p.2.im} := by
  obtain ⟨a,ha,hbound⟩ := uniform_bound hK hδ
  exact tendstoUniformlyOn_tsum ((gaussian ha).comp_injective (i:=fun v : Lattice N => v.val) Subtype.val_injective)
    (fun v p hp => hbound N p.1 hp.1 p.2 hp.2 v)

lemma continuous_term {N : ℕ} (v : Lattice N) :
    Continuous (fun p : ℍ×ℍ => term p.1 p.2 v) := by
  have hR : Continuous (fun p : ℍ×ℍ => majorant p.1 (real v.val)) :=
    TernaryThetaCoercivity.continuous_majorant.comp (f:=fun p : ℍ×ℍ => (p.1,real v.val))
      (continuous_fst.prodMk continuous_const)
  have hu : Continuous (fun p : ℍ×ℍ => p.2.re) := UpperHalfPlane.continuous_re.comp continuous_snd
  have hv : Continuous (fun p : ℍ×ℍ => p.2.im) := UpperHalfPlane.continuous_im.comp continuous_snd
  unfold term
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (((continuous_const.mul hv).neg).mul hR)).add
      ((Complex.continuous_ofReal.comp ((continuous_const.mul hu).mul continuous_const)).mul continuous_const))

lemma continuousOn_raw (N : ℕ) {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    ContinuousOn (fun p : ℍ×ℍ => raw N p.1 p.2) {p | p.1∈K ∧ δ≤p.2.im} := by
  obtain ⟨a,ha,hbound⟩ := uniform_bound hK hδ
  exact continuousOn_tsum (fun v => (continuous_term v).continuousOn)
    ((gaussian ha).comp_injective (i:=fun v : Lattice N => v.val) Subtype.val_injective)
    (fun v p hp => hbound N p.1 hp.1 p.2 hp.2 v)

lemma continuous_raw (N : ℕ) : Continuous (fun p : ℍ×ℍ => raw N p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨K,hK,hKp⟩ := exists_compact_mem_nhds p.1
  have hδ : 0<p.2.im/2 := by positivity
  apply (continuousOn_raw N hK hδ).continuousAt
  have hz : {x : ℍ×ℍ | x.1∈K}∈nhds p := continuous_fst.continuousAt.preimage_mem_nhds hKp
  have hτ : {x : ℍ×ℍ | p.2.im/2≤x.2.im}∈nhds p :=
    (UpperHalfPlane.continuous_im.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Ici_mem_nhds (by change p.2.im/2<p.2.im; linarith [p.2.im_pos]))
  exact inter_mem hz hτ

end DirichletWeylBound.TernaryThetaKernel
