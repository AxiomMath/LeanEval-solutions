module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspScatteringPole
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactLaplaceDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScatteringGammaStrip

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPacketGrowth
open Complex Set AllCuspLogPackets AllCuspComplexLogPackets AllCuspScatteringPole AllCuspFiniteCells
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma exists_prefactor_bound (i j : SingularCusp χ) : ∃ C : ℝ, 0<C ∧
    ∀ σ ∈ Icc (3/4:ℝ) (5/4), ∀ t : ℝ, ‖prefactor χ i j ((σ:ℂ)+I*(t:ℂ))‖≤C := by
  obtain ⟨G,hG,_,hg⟩ := ScatteringGammaStrip.exists_gamma_strip_bound
  have hscale : (scale χ i j:ℂ) ≠ 0 := ofReal_ne_zero.mpr (scale_pos χ i j).ne'
  have hc : Continuous (fun x : ℝ=>(scale χ i j:ℂ)^(-(2*(x:ℂ)))*AllCuspPrimitiveRows.multiplicity χ i j) :=
    (((continuous_const.mul Complex.continuous_ofReal).neg).const_cpow (Or.inl hscale)).mul continuous_const
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(3/4:ℝ)) (b:=5/4)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨G*(max D 0+1),mul_pos (by linarith) (by positivity),?_⟩
  intro σ hσ t
  have hp : ‖(scale χ i j:ℂ)^(-(2*((σ:ℂ)+I*(t:ℂ))))*AllCuspPrimitiveRows.multiplicity χ i j‖=
      ‖(scale χ i j:ℂ)^(-(2*(σ:ℂ)))*AllCuspPrimitiveRows.multiplicity χ i j‖ := by
    simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (scale_pos χ i j)]
    congr 2
    simp
  unfold prefactor
  rw [←ScatteringGammaStrip.gamma_ratio (by simp; linarith [hσ.1]),mul_assoc,norm_mul,hp]
  apply mul_le_mul (hg σ t hσ.1 hσ.2) ((hD σ hσ).trans (by linarith [le_max_left D 0]))
    (norm_nonneg _) (by linarith)

lemma exists_completed_bound (i j : SingularCusp χ) : ∃ C : ℝ, 0<C ∧
    ∀ σ ∈ Icc (3/4:ℝ) (5/4), ∀ t : ℝ, ‖completed χ i j ((σ:ℂ)+I*(t:ℂ))‖≤C*(1+|t|)^2 := by
  obtain ⟨C,hC,hc⟩ := exists_prefactor_bound χ i j
  obtain ⟨D,hD,hd⟩ := FiniteRowGrowth.exists_regularized_bound (⟨q,NeZero.pos q⟩:ℕ+)
    (AllCuspFiniteRowKernel.rowKernel (q:=q) χ i j)
  refine ⟨25*C*D,by positivity,?_⟩
  intro σ hσ t
  have hn : 1+‖2*((σ:ℂ)+I*(t:ℂ))‖≤5*(1+|t|) := by
    have h := Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*(t:ℂ))
    simp only [add_re,ofReal_re,mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,sub_self,add_zero,
      add_im,mul_im,zero_add,one_mul] at h
    rw [abs_of_pos (by linarith [hσ.1])] at h
    rw [norm_mul]
    norm_num
    linarith [hσ.2,abs_nonneg t]
  have hd' : ‖FiniteRowRegularized.regularized (⟨q,NeZero.pos q⟩:ℕ+)
      (AllCuspFiniteRowKernel.rowKernel (q:=q) χ i j) (2*((σ:ℂ)+I*(t:ℂ)))‖≤D*(5*(1+|t|))^2 :=
    (hd _ (by simp; linarith [hσ.1])).trans (by gcongr)
  unfold completed
  simp only [norm_mul]
  have hh : ‖(1/2:ℂ)‖≤1 := by norm_num
  calc
    _ ≤ 1*C*(D*(5*(1+|t|))^2) := by gcongr; exact hc σ hσ t
    _ = _ := by ring

/-- Genuine rapid decay of the actual pole-removed all-cusp packet, uniformly on the contour strip. -/
lemma exists_kernelCompleted_decay (i j : SingularCusp χ) (g h : Test) (N : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ σ ∈ Icc (3/4:ℝ) (5/4), ∀ t : ℝ,
      (1+|t|)^N*‖kernelCompleted χ i j g h ((σ:ℂ)+I*(t:ℂ))‖≤C := by
  obtain ⟨C,hC,hb⟩ := CompactLaplaceDecay.uniform_pair_decay g.property.1 g.property.2
    h.property.1 h.property.2 (3/4) (5/4) (N+2)
  obtain ⟨D,hD,hd⟩ := exists_completed_bound χ j i
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro σ hσ t
  rw [kernelCompleted,norm_mul]
  calc
    _ ≤ (1+|t|)^N*(‖CompactReflectedLaplace.pair g.val h.val ((σ:ℂ)+I*(t:ℂ))‖*(D*(1+|t|)^2)) := by gcongr; exact hd σ hσ t
    _ = ((1+|t|)^(N+2)*‖CompactReflectedLaplace.pair g.val h.val ((σ:ℂ)+I*(t:ℂ))‖)*D := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb σ hσ t) hD.le

end DirichletWeylBound.AllCuspPacketGrowth
