module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPatchedKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowCriticalGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactLaplaceDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCriticalGrowth
open Complex Set AllCuspLogPackets AllCuspComplexLogPackets AllCuspFiniteCells
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma exists_scattering_bound (i j : SingularCusp χ) : ∃ C : ℝ, 0<C ∧
    ∀ σ t : ℝ, 1/2≤σ → σ≤3/4 → 1≤|t| →
      ‖AllCuspScatteringContinuation.continued χ i j ((σ:ℂ)+I*(t:ℂ))‖≤C*(1+|t|)^15 := by
  obtain ⟨C,hC,hc⟩ := FiniteRowCriticalGrowth.exists_bound (⟨q,NeZero.pos q⟩:ℕ+)
    (AllCuspFiniteRowKernel.rowKernel (q:=q) χ i j) (AllCuspRowParity.mass_even χ i j)
  have hscale : (scale χ i j:ℂ)≠0 := ofReal_ne_zero.mpr (scale_pos χ i j).ne'
  have hh : Continuous (fun x : ℝ=>(scale χ i j:ℂ)^(-(2*(x:ℂ)))*AllCuspPrimitiveRows.multiplicity χ i j) :=
    (((continuous_const.mul Complex.continuous_ofReal).neg).const_cpow (Or.inl hscale)).mul continuous_const
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(1/2:ℝ)) (b:=3/4)).exists_bound_of_continuousOn hh.continuousOn
  refine ⟨C*(max D 0+1),by positivity,?_⟩
  intro σ t hσ hσ1 ht
  have hp : ‖(scale χ i j:ℂ)^(-(2*((σ:ℂ)+I*(t:ℂ))))*AllCuspPrimitiveRows.multiplicity χ i j‖=
      ‖(scale χ i j:ℂ)^(-(2*(σ:ℂ)))*AllCuspPrimitiveRows.multiplicity χ i j‖ := by
    simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (scale_pos χ i j)]
    congr 2
    simp
  unfold AllCuspScatteringContinuation.continued
  rw [←ScatteringGammaStrip.gamma_ratio (by simp; linarith)]
  have he (a b c d : ℂ) : a*(b*(c*d))=(a*d)*(b*c) := by ring
  rw [he,norm_mul,hp]
  calc
    _ ≤ (C*(1+|t|)^15)*(max D 0+1) :=
      mul_le_mul (hc σ t hσ hσ1 ht) ((hD σ ⟨hσ,hσ1⟩).trans (by linarith [le_max_left D 0]))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma exists_large_height_decay (i j : SingularCusp χ) (g h : Test) (N : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ σ t : ℝ, 1/2≤σ → σ≤3/4 → 1≤|t| →
      (1+|t|)^N*‖AllCuspPatchedKernel.patched χ i j g h ((σ:ℂ)+I*(t:ℂ))‖≤C := by
  obtain ⟨C,hC,hc⟩ := CompactLaplaceDecay.uniform_pair_decay g.property.1 g.property.2
    h.property.1 h.property.2 (1/2) (3/4) (N+15)
  obtain ⟨D,hD,hd⟩ := exists_scattering_bound χ j i
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro σ t hσ hσ1 ht
  have he : (σ:ℂ)+I*(t:ℂ)≠1/2 := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
    norm_num [hi] at ht
  rw [AllCuspPatchedKernel.patched_eq χ i j g h he,AllCuspMeromorphicPacket.kernel,norm_mul]
  calc
    _ ≤ (1+|t|)^N*(‖CompactReflectedLaplace.pair g.val h.val ((σ:ℂ)+I*(t:ℂ))‖*(D*(1+|t|)^15)) := by
      gcongr
      exact hd σ t hσ hσ1 ht
    _ = ((1+|t|)^(N+15)*‖CompactReflectedLaplace.pair g.val h.val ((σ:ℂ)+I*(t:ℂ))‖)*D := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hc σ ⟨hσ,hσ1⟩ t) hD.le

lemma exists_decay (i j : SingularCusp χ) (g h : Test) (N : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ σ t : ℝ, 1/2≤σ → σ≤3/4 →
      (1+|t|)^N*‖AllCuspPatchedKernel.patched χ i j g h ((σ:ℂ)+I*(t:ℂ))‖≤C := by
  let S : Set (ℝ×ℝ) := Icc (1/2:ℝ) (3/4) ×ˢ Icc (-1:ℝ) 1
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hf : ContinuousOn (fun p : ℝ×ℝ=>AllCuspPatchedKernel.patched χ i j g h ((p.1:ℂ)+I*(p.2:ℂ))) S := by
    intro p hp
    have ha := AllCuspPatchedKernel.analyticAt_patched χ i j g h
      (s:=(p.1:ℂ)+I*(p.2:ℂ)) (by simpa using hp.1.1) (by
        intro he
        have hre := congrArg Complex.re he
        simp at hre
        linarith [hp.1.2])
    have hg : ContinuousAt (fun p : ℝ×ℝ=>(p.1:ℂ)+I*(p.2:ℂ)) p := by fun_prop
    exact (ha.continuousAt.comp (f:=fun p : ℝ×ℝ=>(p.1:ℂ)+I*(p.2:ℂ)) hg).continuousWithinAt
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn hf
  obtain ⟨C,hC,hc⟩ := exists_large_height_decay χ i j g h N
  refine ⟨C+2^N*(max D 0+1),by positivity,?_⟩
  intro σ t hσ hσ1
  by_cases ht : 1≤|t|
  · exact (hc σ t hσ hσ1 ht).trans (le_add_of_nonneg_right (by positivity))
  · have ht' : |t|≤1 := (lt_of_not_ge ht).le
    have hp : (σ,t)∈S := ⟨⟨hσ,hσ1⟩,abs_le.mp ht'⟩
    calc
      _ ≤ 2^N*(max D 0+1) := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) N)
          ((hD (σ,t) hp).trans (by linarith [le_max_left D 0])) (norm_nonneg _) (by positivity)
      _ ≤ _ := by linarith

end DirichletWeylBound.AllCuspCriticalGrowth
