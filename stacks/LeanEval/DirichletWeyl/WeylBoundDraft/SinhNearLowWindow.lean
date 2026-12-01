module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhNearFrequencyMask
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhNearLogPhaseIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadUniformLogProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SinhNearLowWindow
open Complex Real Set ProductMellin
open scoped ContDiff

/-- The literal broad cutoff multiplied by the genuine smooth normalized-frequency mask. -/
def value (a : BroadUniformLogProfile.Index) (L : ℝ) (m : Fin 3→ℝ) (z : Space 4) : ℂ :=
  BroadUniformLogProfile.family.value a z*
    SinhNearFrequencyMask.mask L (SinhNearLogPhaseIdentity.frequency m z)

lemma smooth (a : BroadUniformLogProfile.Index) (L : ℝ) (m : Fin 3→ℝ) : ContDiff ℝ ∞ (value a L m) := by
  apply (BroadUniformLogProfile.family.smooth a).mul
  apply (SinhNearFrequencyMask.smooth L).comp
  apply contDiff_pi.mpr
  intro i
  unfold SinhNearLogPhaseIdentity.frequency
  fun_prop

lemma support (a : BroadUniformLogProfile.Index) (L : ℝ) (m : Fin 3→ℝ) :
    Function.support (value a L m)⊆BroadLogCutoffFamily.box := by
  intro z hz
  apply BroadUniformLogProfile.family.support a
  apply subset_closure
  intro he
  exact hz (by simp [value,he])

lemma mask_support {L : ℝ} (hL : 0<L) {m : Fin 3→ℝ} (hm : SinhNearFrequencyMask.mask L m≠0) (i : Fin 3) :
    |m i|≤2*L := by
  have hi := Finset.prod_ne_zero_iff.mp hm i (Finset.mem_univ i)
  have hb := abs_le.mpr (ShortSmallCutoff.support_subset hi)
  rw [abs_div,abs_of_pos hL] at hb
  exact (div_le_iff₀ hL).mp hb

/-- A nonzero low-frequency broad packet has its actual base frequencies bounded by 8L. -/
lemma base_frequency_bound {L : ℝ} (hL : 0<L) {m : Fin 3→ℝ} {z : Space 4}
    (hz : z∈BroadLogCutoffFamily.box)
    (hm : SinhNearFrequencyMask.mask L (SinhNearLogPhaseIdentity.frequency m z)≠0) (i : Fin 3) :
    |m i|≤8*L := by
  have hb := mask_support hL hm i
  have he : Real.exp (z i.castSucc-z 3)≤4 := by
    calc
      _ ≤ Real.exp (Real.log 2+Real.log 2) := Real.exp_le_exp.mpr (by linarith [(hz i.castSucc).2,(hz 3).1])
      _ = 4 := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)];norm_num
  have heq : |m i|=|SinhNearLogPhaseIdentity.frequency m z i| *Real.exp (z i.castSucc-z 3) := by
    unfold SinhNearLogPhaseIdentity.frequency
    rw [abs_mul,abs_of_pos (Real.exp_pos _),mul_assoc,←Real.exp_add]
    simp
  rw [heq]
  exact (mul_le_mul hb he (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

lemma zero_of_large (a : BroadUniformLogProfile.Index) {L : ℝ} (hL : 0<L) {m : Fin 3→ℝ}
    (hm : ∃i,8 * L < |m i|) : value a L m=0 := by
  funext z
  by_contra hn
  have hs := support a L m hn
  have hmask : SinhNearFrequencyMask.mask L (SinhNearLogPhaseIdentity.frequency m z)≠0 :=
    fun he=>hn (by simp [value,he])
  obtain ⟨i,hi⟩ := hm
  exact (not_lt_of_ge (base_frequency_bound hL hs hmask i)) hi

/-- Fixed smooth geometric family for the low-frequency mask in logarithmic H coordinates. -/
def joint (p : (Space 4)×(Fin 3→ℝ)) : ℂ :=
  SinhNearFrequencyMask.mask 1 (SinhNearLogPhaseIdentity.frequency p.2 p.1)

lemma smooth_joint : ContDiff ℝ ∞ joint := by
  apply (SinhNearFrequencyMask.smooth 1).comp
  apply contDiff_pi.mpr
  intro i
  unfold SinhNearLogPhaseIdentity.frequency
  fun_prop

lemma mask_normalized (L : ℝ) (m : Fin 3→ℝ) (z : Space 4) :
    SinhNearFrequencyMask.mask L (SinhNearLogPhaseIdentity.frequency m z)=joint (z,fun i=>m i/L) := by
  unfold SinhNearFrequencyMask.mask joint SinhNearLogPhaseIdentity.frequency
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  ring

/-- The genuine broad low-frequency window has uniform full logarithmic jets, independent
of L and of the original frequency vector. Inactive packets vanish identically. -/
theorem exists_bound (N : ℕ) : ∃C : ℝ,0<C ∧ ∀a : BroadUniformLogProfile.Index,
    ∀L : ℝ,0<L → ∀m : Fin 3→ℝ,∀j≤N,∀z : Space 4,
    ‖iteratedFDeriv ℝ j (value a L m) z‖≤C := by
  obtain ⟨D,hD,hd⟩ := CompactJetBounds.exists_jet_bound smooth_joint
    ((ProductMellin.isCompact_box (fun _ : Fin 4=>-Real.log 2) (fun _=>Real.log 2)).prod
      (isCompact_Icc : IsCompact (Icc (fun _ : Fin 3=>(-8:ℝ)) (fun _=>(8:ℝ))))) N
  obtain ⟨A,hA,ha⟩ := BroadUniformLogProfile.family.jets N
  refine ⟨2^N*A*D,by positivity,?_⟩
  intro a L hL m
  by_cases hm : ∀i,|m i|≤8*L
  · have hparam : (fun i=>m i/L)∈Icc (fun _ : Fin 3=>(-8:ℝ)) (fun _=>(8:ℝ)) := by
      have hb (i : Fin 3) : |m i/L|≤8 := by rw [abs_div,abs_of_pos hL];exact (div_le_iff₀ hL).mpr (by nlinarith [hm i])
      exact ⟨fun i=>(abs_le.mp (hb i)).1,fun i=>(abs_le.mp (hb i)).2⟩
    apply CompactJetBounds.jet_bound_global (ProductMellin.isCompact_box _ _).isClosed (support a L m) (by positivity) N
    intro j hj z hz
    have hmask := (SinhNearFrequencyMask.smooth L).comp (show ContDiff ℝ ∞ (SinhNearLogPhaseIdentity.frequency m) from by
      apply contDiff_pi.mpr;intro i;unfold SinhNearLogPhaseIdentity.frequency;fun_prop)
    have hh := FourierProfileCalculus.mul_jet_bound (BroadUniformLogProfile.family.smooth a) hmask (by linarith : 0≤A) (by linarith : 0≤D) (by norm_num : (0:ℝ)≤1) j z
      (fun i hi=>by simpa only [one_pow,mul_one] using ha a i (hi.trans hj) z hz)
      (fun i hi=>by
        simp only [Function.comp_def]
        simp_rw [mask_normalized]
        simpa only [one_pow,mul_one] using (PartialJetNorm.norm_slice_le smooth_joint i z (fun i=>m i/L)).trans
          (hd i (hi.trans hj) (z,fun i=>m i/L) ⟨hz,hparam⟩))
    simp only [one_pow,mul_one] at hh
    exact hh.trans (by gcongr;norm_num)
  · have he : ∃i,8 * L < |m i| := by simpa only [not_forall,not_le] using hm
    rw [zero_of_large a hL he]
    intro j _ z
    simp only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    positivity
end DirichletWeylBound.SinhNearLowWindow
