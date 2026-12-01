module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineOddBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineOddRegularity
open UpperHalfPlane Complex Set Filter
open TernaryThetaAffineOddFinite TernaryThetaAffineOddBounds TernaryThetaOddSchwartz

open scoped MatrixGroups

variable {q : ℕ} [NeZero q]

lemma indexed_formula (χ : DirichletCharacter ℂ q) (z τ : ℍ) (w : Fin 3→ℤ) :
    indexedTerm χ z τ w=TernaryThetaAffineFinite.indexed χ w*
      ((negative z (TernaryThetaCosetKernel.point (q*q) 0 w):ℂ)*
        TernaryThetaCosetKernel.term (q*q) 0 z τ w) := by
  rw [TernaryThetaCosetRegularity.point_zero]
  unfold indexedTerm term TernaryThetaCosetKernel.term
  rw [TernaryThetaCosetRegularity.point_zero,test_apply]
  rfl

lemma continuous_indexed (χ : DirichletCharacter ℂ q) (w : Fin 3→ℤ) :
    Continuous (fun p : ℍ×ℍ=>indexedTerm χ p.1 p.2 w) := by
  simp_rw [indexed_formula]
  have hn := (TernaryThetaOddVectorRegularity.continuous_negative
    (TernaryThetaCosetKernel.point (q*q) 0 w)).comp (continuous_fst : Continuous (Prod.fst : ℍ×ℍ→ℍ))
  have ht := TernaryThetaCosetRegularity.continuous_term (q*q) 0 w
  exact continuous_const.mul ((Complex.continuous_ofReal.comp hn).mul ht)

lemma continuousOn_raw (χ : DirichletCharacter ℂ q) {K : Set ℍ} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0<δ) :
    ContinuousOn (fun p : ℍ×ℍ=>raw χ p.1 p.2) {p | p.1∈K ∧ δ≤p.2.im} := by
  simp_rw [raw_eq]
  obtain ⟨b,hb,h⟩ := uniform_bound χ hK hδ
  exact continuousOn_tsum (fun w=>(continuous_indexed χ w).continuousOn) hb
    (fun w p hp=>h p.1 hp.1 p.2 hp.2 w)

lemma continuous_raw (χ : DirichletCharacter ℂ q) : Continuous (fun p : ℍ×ℍ=>raw χ p.1 p.2) := by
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

lemma continuous_normalized (χ : DirichletCharacter ℂ q) :
    Continuous (fun p : ℍ×ℍ=>normalized χ p.1 p.2) := by
  unfold normalized
  apply Continuous.mul _ (continuous_raw χ)
  apply Complex.continuous_ofReal.comp
  exact ((UpperHalfPlane.continuous_im.comp continuous_snd).rpow_const
    (fun p=>Or.inl p.2.im_pos.ne'))

lemma cusp_normalized_bound (χ : DirichletCharacter ℂ q) (σ : SL(2,ℤ))
    {δ : ℝ} (hδ : 0<δ) (M : ℝ) :
    ∃C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im → τ.im≤M →
      ‖normalized χ (σ • z) τ‖≤C*z.im^6 := by
  obtain ⟨C,hC,h⟩ := cusp_raw_bound χ σ hδ
  refine ⟨(max M 0)^(3/2:ℝ)*C,mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) hC,?_⟩
  intro z hx hy τ hτ hM
  rw [normalized,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg τ.im_pos.le _)]
  calc
    _≤(max M 0)^(3/2:ℝ)*(C*z.im^6) :=
      mul_le_mul (Real.rpow_le_rpow τ.im_pos.le (hM.trans (le_max_left _ _)) (by norm_num))
        (h z hx hy τ hτ) (norm_nonneg _) (Real.rpow_nonneg (le_max_right _ _) _)
    _=_ := by ring

end DirichletWeylBound.TernaryThetaAffineOddRegularity
