module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadCutoffLogJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadFourCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalProfileDyadic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.BroadLogCutoffFamily
open ProductMellin
abbrev Params := (Fin 4 → ℝ)×(Fin 4 → ℝ)
abbrev Space := ProductMellin.Space 4

def params : Set Params := Icc ((fun _=>0),(fun _=>0)) ((fun _=>2),(fun _=>4))
def box : Set Space := ProductMellin.box (fun _=>-Real.log 2) (fun _=>Real.log 2)

/-- Fixed smooth eight-parameter family of literal normalized four-coordinate cutoffs. -/
def joint (p : Params×Space) : ℂ :=
  ((∏i : Fin 4,BroadCutoffNormalization.joint ((p.1.1 i,p.1.2 i),p.2 i)):ℝ)

lemma contDiff_joint : ContDiff ℝ ∞ joint := by
  have hc : ContDiff ℝ ∞ (fun p : Params×Space=>
      ∏i : Fin 4,BroadCutoffNormalization.joint ((p.1.1 i,p.1.2 i),p.2 i)) := by
    apply contDiff_prod
    intro i _
    apply BroadCutoffNormalization.contDiff_joint.comp
    exact ((contDiff_apply ℝ (fun _ => ℝ) i |>.comp (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_apply ℝ (fun _ => ℝ) i |>.comp (contDiff_snd.comp contDiff_fst))).prodMk
      ((contDiff_coordinate i).comp contDiff_snd)
  exact Complex.ofRealCLM.contDiff.comp hc

lemma support_slice (p : Params) : Function.support (fun z=>joint (p,z))⊆box := by
  intro z hz i
  have hp : (∏i : Fin 4,BroadCutoffNormalization.joint ((p.1 i,p.2 i),z i))≠0 := by
    intro he
    exact hz (by simp [joint,he])
  exact BroadCutoffLogJets.support_slice (p.1 i,p.2 i)
    ((Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i))

lemma compact_slice (p : Params) : HasCompactSupport (fun z=>joint (p,z)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_box _ _) (support_slice p)

/-- Uniform all-order operator jets on a common logarithmic box, without scale losses. -/
theorem exists_bound (N : ℕ) : ∃C : ℝ,1≤C ∧ ∀p∈params,∀j≤N,∀z : Space,
    ‖iteratedFDeriv ℝ j (fun z=>joint (p,z)) z‖≤C := by
  obtain ⟨C,hC,hb⟩ := CompactJetBounds.exists_jet_bound contDiff_joint
    (isCompact_Icc.prod (isCompact_box (fun _ : Fin 4=>-Real.log 2) (fun _=>Real.log 2))) N
  refine ⟨C,hC,?_⟩
  intro p hp
  apply CompactJetBounds.jet_bound_global (isCompact_box _ _).isClosed (support_slice p) (by linarith) N
  intro j hj z hz
  exact (PartialJetNorm.norm_slice_snd_le contDiff_joint j p z).trans (hb j hj (p,z) ⟨hp,hz⟩)

/-- The normalized physical point uses the actual dyadic scales 2^k/2. -/
def point (L : Fin 4 → ℝ) (z : Space) : Space := WithLp.toLp 2 (fun i=>L i*Real.exp (-z i))

def parameters (N : Fin 4 → ℕ) (L : Fin 4 → ℝ) : Params :=
  ((fun i=>min (L i) 2),(fun i=>min (L i/((N i:ℝ)+1)) 4))

lemma parameters_mem (N : Fin 4 → ℕ) {L : Fin 4 → ℝ} (hL : ∀i,0≤L i) : parameters N L∈params := by
  constructor
  · exact ⟨fun i=>le_min (hL i) (by norm_num),fun i=>le_min (div_nonneg (hL i) (by positivity)) (by norm_num)⟩
  · exact ⟨fun i=>min_le_right _ _,fun i=>min_le_right _ _⟩

lemma dyadic_window (k : ℕ) (t : ℝ) :
    DyadicPartition.piece k (2*((2:ℝ)^k/2*t))=DyadicPartition.window t := by
  unfold DyadicPartition.piece
  congr 1
  field_simp

/-- Exact identification with the original four-dimensional dyadic window and the broad cutoff. -/
theorem normalized (N : Fin 4 → ℕ) (k : PhysicalProfileDyadic.Index 4) (z : Space) :
    ((PhysicalProfileDyadic.weight k (point (PhysicalProfileDyadic.scales k) z)*
      BroadFourCutoff.value N (point (PhysicalProfileDyadic.scales k) z):ℝ):ℂ)=
        joint (parameters N (PhysicalProfileDyadic.scales k),z) := by
  unfold joint parameters PhysicalProfileDyadic.weight BroadFourCutoff.value
  rw [←Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change DyadicPartition.piece (k i) (2*((2:ℝ)^(k i)/2*Real.exp (-z i)))*
    BroadIntegerCutoff.scalar (N i) (PhysicalProfileDyadic.scales k i*Real.exp (-z i))=_
  rw [dyadic_window]
  exact BroadCutoffNormalization.log_normalized (N i) (PhysicalProfileDyadic.scales k i) (z i)

/-- The actual normalized four-dimensional dyadic cutoff family has one constant before
all original integer cutoffs and all dyadic indices. -/
theorem exists_normalized_bound (J : ℕ) : ∃C : ℝ,1≤C ∧ ∀N : Fin 4 → ℕ,
    ∀k : PhysicalProfileDyadic.Index 4,∀j≤J,∀z : Space,
      ‖iteratedFDeriv ℝ j (fun z =>
        ((PhysicalProfileDyadic.weight k (point (PhysicalProfileDyadic.scales k) z)*
          BroadFourCutoff.value N (point (PhysicalProfileDyadic.scales k) z):ℝ):ℂ)) z‖≤C := by
  obtain ⟨C,hC,hb⟩ := exists_bound J
  refine ⟨C,hC,?_⟩
  intro N k j hj z
  have he : (fun z =>
      ((PhysicalProfileDyadic.weight k (point (PhysicalProfileDyadic.scales k) z)*
        BroadFourCutoff.value N (point (PhysicalProfileDyadic.scales k) z):ℝ):ℂ))=
      fun z => joint (parameters N (PhysicalProfileDyadic.scales k),z) := funext (normalized N k)
  rw [he]
  exact hb _ (parameters_mem N (fun i=>(PhysicalProfileDyadic.scales_pos k i).le)) j hj z

end DirichletWeylBound.BroadLogCutoffFamily
