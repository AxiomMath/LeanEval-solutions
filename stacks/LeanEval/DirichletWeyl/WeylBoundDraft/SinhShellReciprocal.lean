module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellSignedPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSinhReciprocal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.SinhShellReciprocal
open SinhShellMellinPhase

def coefficient (K r B Y w : ℝ) : ℂ :=
  ((2*K)*ShortSinhReciprocal.regularInv ((2*K)*(-2*B-Y*kernel (r,w))) : ℝ)

lemma smooth_family (K : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ×(ℝ×(ℝ×ℝ))=>coefficient K p.2.1 p.2.2.1 p.2.2.2 p.1) := by
  unfold coefficient
  apply Complex.ofRealCLM.contDiff.comp
  apply contDiff_const.mul
  apply ShortSinhReciprocal.smooth_regularInv.comp
  apply contDiff_const.mul
  exact (contDiff_const.mul contDiff_snd.snd.fst).sub
    (contDiff_snd.snd.snd.mul (smooth_kernel.comp (contDiff_snd.fst.prodMk contDiff_fst)))

lemma smooth (K r B Y : ℝ) : ContDiff ℝ ∞ (coefficient K r B Y) :=
  (smooth_family K).comp (contDiff_id.prodMk (contDiff_const (c:=(r,(B,Y)))))

lemma identity {K r B Y w : ℝ}(h : 1/2≤|(2*K)*(-2*B-Y*kernel (r,w))|) :
    coefficient K r B Y w*((-2*B-Y*kernel (r,w):ℝ):ℂ)=1 := by
  rw [coefficient,←Complex.ofReal_mul]
  have hh := ShortSinhReciprocal.reciprocal_identity h
  rw [show (2*K*ShortSinhReciprocal.regularInv ((2*K)*(-2*B-Y*kernel (r,w))))*
      (-2*B-Y*kernel (r,w))=ShortSinhReciprocal.regularInv ((2*K)*(-2*B-Y*kernel (r,w)))*
        ((2*K)*(-2*B-Y*kernel (r,w))) by ring,hh,Complex.ofReal_one]

/-- Every normalized reciprocal jet is bounded uniformly in the physical shell radius and frequencies. -/
lemma exists_jets (N : ℕ)(K : ℝ) : ∃D : ℝ,1≤D ∧ ∀r∈Icc (0:ℝ) (1/2),∀B Y : ℝ,
    |B|≤1 → |Y|≤1 → ∀n≤N,∀w∈Icc (1/2:ℝ) 2,
      ‖iteratedDeriv n (coefficient K r B Y) w‖≤D := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound (smooth_family K)
    ((isCompact_Icc : IsCompact (Icc (1/2:ℝ) 2)).prod
      ((isCompact_Icc : IsCompact (Icc (0:ℝ) (1/2))).prod
        ((isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).prod
          (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1))))) N
  refine ⟨D,hD,?_⟩
  intro r hr B Y hB hY n hn w hw
  rw [←norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (PartialJetNorm.norm_slice_le (smooth_family K) n w (r,(B,Y))).trans
    (hb n hn (w,(r,(B,Y))) ⟨hw,hr,abs_le.mp hB,abs_le.mp hY⟩)

end DirichletWeylBound.SinhShellReciprocal
