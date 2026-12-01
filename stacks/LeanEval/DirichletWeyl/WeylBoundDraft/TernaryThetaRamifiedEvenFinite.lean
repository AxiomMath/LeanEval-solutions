module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddFinite

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedEvenFinite
open UpperHalfPlane Complex Set Filter
open TernaryThetaLattice TernaryGaussianLattice
open TernaryThetaRamifiedOddFinite (finite finite_norm)

variable {q : ℕ}

/-- Original character on the original level-q² lattice, times the existing even Gaussian. -/
def term (χ : DirichletCharacter ℂ q) (z τ : ℍ) (v : Lattice (q*q)) : ℂ :=
  finite χ v*TernaryThetaSchwartz.gaussian z τ (real v.val)

lemma term_eq (χ : DirichletCharacter ℂ q) (z τ : ℍ) (v : Lattice (q*q)) :
    term χ z τ v=finite χ v*TernaryThetaKernel.term z τ v := by
  rw [term,TernaryThetaSchwartz.gaussian_apply,TernaryThetaPartialDerivatives.scalarTerm_eq_term]

lemma norm_term_le [NeZero q] (χ : DirichletCharacter ℂ q) (z τ : ℍ) (v : Lattice (q*q)) :
    ‖term χ z τ v‖≤‖TernaryThetaKernel.term z τ v‖ := by
  rw [term_eq,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (finite_norm χ v)

lemma summable_term [NeZero q] (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    Summable (term χ z τ) := by
  apply Summable.of_norm
  exact (TernaryThetaKernel.summable_norm z τ).of_nonneg_of_le
    (fun _=>norm_nonneg _) (norm_term_le χ z τ)

def raw (χ : DirichletCharacter ℂ q) (z τ : ℍ) : ℂ := ∑'v : Lattice (q*q),term χ z τ v

/-- Signature-(2,1) even-real normalization, exactly sqrt(Im τ). -/
def normalized (χ : DirichletCharacter ℂ q) (z τ : ℍ) : ℂ := (Real.sqrt τ.im:ℂ)*raw χ z τ

lemma continuous_term (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) :
    Continuous (fun p : ℍ×ℍ=>term χ p.1 p.2 v) := by
  simp_rw [term_eq]
  exact continuous_const.mul (TernaryThetaKernel.continuous_term v)

lemma uniform_bound [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    ∃b : Lattice (q*q)→ℝ,Summable b ∧ ∀z∈K,∀τ : ℍ,δ≤τ.im → ∀v,‖term χ z τ v‖≤b v := by
  obtain ⟨a,ha,h⟩ := TernaryThetaKernel.uniform_bound hK hδ
  refine ⟨fun v=>Real.exp (-a*‖real v.val‖^2),
    (gaussian ha).comp_injective (i:=fun v : Lattice (q*q)=>v.val) Subtype.val_injective,?_⟩
  intro z hz τ hτ v
  exact (norm_term_le χ z τ v).trans (h (q*q) z hz τ hτ v)

lemma continuousOn_raw [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    ContinuousOn (fun p : ℍ×ℍ=>raw χ p.1 p.2) {p | p.1∈K ∧ δ≤p.2.im} := by
  obtain ⟨b,hb,h⟩ := uniform_bound χ hK hδ
  exact continuousOn_tsum (fun v=>(continuous_term χ v).continuousOn) hb
    (fun v p hp=>h p.1 hp.1 p.2 hp.2 v)

lemma continuous_raw [NeZero q] (χ : DirichletCharacter ℂ q) :
    Continuous (fun p : ℍ×ℍ=>raw χ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨K,hK,hKp⟩ := exists_compact_mem_nhds p.1
  have hδ : 0<p.2.im/2 := by positivity
  apply (continuousOn_raw χ hK hδ).continuousAt
  have hz : {x : ℍ×ℍ | x.1∈K}∈nhds p := continuous_fst.continuousAt.preimage_mem_nhds hKp
  have hτ : {x : ℍ×ℍ | p.2.im/2≤x.2.im}∈nhds p :=
    (UpperHalfPlane.continuous_im.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Ici_mem_nhds (by change p.2.im/2<p.2.im;linarith [p.2.im_pos]))
  exact inter_mem hz hτ

lemma continuous_normalized [NeZero q] (χ : DirichletCharacter ℂ q) :
    Continuous (fun p : ℍ×ℍ=>normalized χ p.1 p.2) := by
  unfold normalized
  exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (UpperHalfPlane.continuous_im.comp continuous_snd))).mul (continuous_raw χ)

end DirichletWeylBound.TernaryThetaRamifiedEvenFinite
