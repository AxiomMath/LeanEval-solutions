module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryPartialFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterPoisson

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryPartialPoisson
open Classical Complex FourierTransform PeriodicPoisson
open scoped SchwartzMap
variable (q : ℕ) [NeZero q]

lemma finite_phase (K : ZMod q→ZMod q→ℂ) (c : ZMod q) (m : ℤ) :
    (q:ℂ)⁻¹*(∑ a : Fin q,K c (a.val:ZMod q)*
      Complex.exp (2*Real.pi*I*m*((a.val:ℝ)/(q:ℝ))))=
      BoundaryPartialFourier.value q K c (-(m:ZMod q)) := by
  simp_rw [CharacterPoisson.phase_eq_stdAddChar]
  unfold BoundaryPartialFourier.value
  congr 1
  simp only [neg_mul,neg_neg]
  apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
  intro a
  have he : ZMod.finEquiv q a=(a.val:ZMod q) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      apply ZMod.val_injective
      change a.val=a.val%(n+1)
      exact (Nat.mod_eq_of_lt a.isLt).symm
  change K c (a.val:ZMod q)*ZMod.stdAddChar ((m:ZMod q)*(a.val:ZMod q))=
    K c (ZMod.finEquiv q a)*ZMod.stdAddChar ((m:ZMod q)*ZMod.finEquiv q a)
  rw [he]

/-- Actual translated finite-residue Poisson sum. The negative DFT is evaluated at -m,
because the genuine lattice Fourier expansion has the positive inverse phase. -/
lemma finite_shift (K : ZMod q→ZMod q→ℂ) (c : ZMod q) (f : 𝓢(ℝ,ℂ)) (u : ℝ) :
    (∑ a : Fin q,K c (a.val:ZMod q)*∑'n : ℤ,f (u+(a.val:ℝ)+(q:ℝ)*n))=
      ∑'m : ℤ,BoundaryPartialFourier.value q K c (-(m:ZMod q))*fourier f ((m:ℝ)/(q:ℝ))*
        Complex.exp (2*Real.pi*I*m*(u/(q:ℝ))) := by
  rw [finite_poisson f (Nat.cast_pos.mpr (NeZero.pos q))]
  have hp (m : ℤ) (a : Fin q) :
      Complex.exp (2*Real.pi*I*m*((u+(a.val:ℝ))/(q:ℝ)))=
        Complex.exp (2*Real.pi*I*m*((a.val:ℝ)/(q:ℝ)))*
          Complex.exp (2*Real.pi*I*m*(u/(q:ℝ))) := by
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [Complex.ofReal_add]
  simp_rw [hp,←mul_assoc,←Finset.sum_mul]
  simp only [Complex.ofReal_natCast]
  rw [←tsum_mul_left]
  apply tsum_congr
  intro m
  calc
    _=((q:ℂ)⁻¹*∑ a : Fin q,K c (a.val:ZMod q)*
        Complex.exp (2*Real.pi*I*m*((a.val:ℝ)/(q:ℝ))))*
        fourier f ((m:ℝ)/(q:ℝ))*Complex.exp (2*Real.pi*I*m*(u/(q:ℝ))) := by
      simp only [Complex.ofReal_natCast]
      ring
    _=_ := by rw [finite_phase];simp only [Complex.ofReal_natCast]

lemma summable_row (K : ZMod q→ZMod q→ℂ) (c : ZMod q) (f : 𝓢(ℝ,ℂ)) (u : ℝ) :
    Summable (fun n : ℤ=>K c (n:ZMod q)*f (u+n)) := by
  let g := SchwartzMap.compSubConstCLM ℂ (-u) f
  have hg : Summable (fun n : ℤ=>‖f (u+n)‖) := by
    simpa only [g,SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add,add_comm] using (summable_int g).norm
  apply Summable.of_norm_bounded (hg.mul_left (∑d : ZMod q,‖K c d‖))
  intro n
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun d _=>norm_nonneg (K c d)) (Finset.mem_univ (n:ZMod q))) (norm_nonneg _)

/-- Full integer row decomposition, retaining negative integers and every original residue. -/
lemma row_eq_residue_sum (K : ZMod q→ZMod q→ℂ) (c : ZMod q) (f : 𝓢(ℝ,ℂ)) (u : ℝ) :
    (∑'n : ℤ,K c (n:ZMod q)*f (u+n))=
      ∑ a : Fin q,K c (a.val:ZMod q)*∑'n : ℤ,f (u+(a.val:ℝ)+(q:ℝ)*n) := by
  let e : ℤ≃Fin q × ℤ := (Int.divModEquiv q).trans (Equiv.prodComm ℤ (Fin q))
  let F : ℤ→ℂ := fun n=>K c (n:ZMod q)*f (u+n)
  have hs0 : Summable F := summable_row q K c f u
  have hs1 : Summable (F ∘ e.symm) := e.symm.summable_iff.mpr hs0
  have hs : Summable (fun p : Fin q × ℤ=>F (e.symm p)) := hs1
  rw [←e.symm.tsum_eq F,hs.tsum_prod,tsum_fintype]
  apply Finset.sum_congr rfl
  intro a _
  rw [←tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [F,e,Equiv.symm_trans_apply,Equiv.prodComm_symm,Equiv.prodComm_apply,
    Prod.swap_prod_mk,Int.divModEquiv_symm_apply]
  push_cast
  simp only [ZMod.natCast_self,mul_zero,zero_add]
  congr 2
  ring

/-- Genuine original weighted row Poisson expansion, with exact q normalization and sign. -/
lemma row_poisson (K : ZMod q→ZMod q→ℂ) (c : ZMod q) (f : 𝓢(ℝ,ℂ)) (u : ℝ) :
    (∑'n : ℤ,K c (n:ZMod q)*f (u+n))=
      ∑'m : ℤ,BoundaryPartialFourier.value q K c (-(m:ZMod q))*fourier f ((m:ℝ)/(q:ℝ))*
        Complex.exp (2*Real.pi*I*m*(u/(q:ℝ))) := by
  rw [row_eq_residue_sum,finite_shift]

end DirichletWeylBound.BoundaryPartialPoisson
