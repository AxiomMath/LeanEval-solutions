module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PartialJetNorm
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ProductMixedJetIdentity
open scoped ContDiff
variable {E P G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- First-coordinate directions followed by second-coordinate directions,
with recursive indexing chosen to match iterated differentiation. -/
def directions (n : ℕ) : (j : ℕ) → (Fin j → E) → (Fin n → P) → Fin (n+j) → E × P
  | 0, _, v => fun i => (0,v i)
  | j+1, u, v => Fin.cons (u 0,0) (directions n j (Fin.tail u) v)

lemma contDiff_partial {F : E × P → G} (hF : ContDiff ℝ ∞ F) (n : ℕ) (p : P) :
    ContDiff ℝ ∞ (fun u => iteratedFDeriv ℝ n (fun p => F (u,p)) p) := by
  let R : ((E × P) [×n]→L[ℝ] G) →L[ℝ] (P [×n]→L[ℝ] G) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n => ContinuousLinearMap.inr ℝ E P)
  have he : (fun u => iteratedFDeriv ℝ n (fun p => F (u,p)) p) =
      fun u => R (iteratedFDeriv ℝ n F (u,p)) := by
    funext u
    exact PartialJetNorm.slice_snd_eq hF n u p
  rw [he]
  exact R.contDiff.comp ((hF.iteratedFDeriv_right (by simp)).comp (contDiff_id.prodMk contDiff_const))

/-- Mixed derivative blocks are exactly restrictions of the genuine full derivative.
No norm loss and no commutation assumption is introduced. -/
theorem block_eq {F : E × P → G} (hF : ContDiff ℝ ∞ F)
    (n j : ℕ) (u : E) (p : P) (a : Fin j → E) (b : Fin n → P) :
    iteratedFDeriv ℝ (n+j) F (u,p) (directions n j a b) =
      (iteratedFDeriv ℝ j (fun u => iteratedFDeriv ℝ n (fun p => F (u,p)) p) u a) b := by
  induction j generalizing u with
  | zero =>
    rw [iteratedFDeriv_zero_apply]
    simpa only [Nat.add_zero,directions,ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.inr_apply] using
      (congrArg (fun L => L b) (PartialJetNorm.slice_snd_eq hF n u p)).symm
  | succ j ih =>
    let H := iteratedFDeriv ℝ (n+j) F
    let K := iteratedFDeriv ℝ j (fun u => iteratedFDeriv ℝ n (fun p => F (u,p)) p)
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n+j) => E × P) G
      (directions n j (Fin.tail a) b)
    let evE := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) (P [×n]→L[ℝ] G) (Fin.tail a)
    let evP := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => P) G b
    have hH : ContDiff ℝ ∞ H := hF.iteratedFDeriv_right (by simp)
    have hK : ContDiff ℝ ∞ K := (contDiff_partial hF n p).iteratedFDeriv_right (by simp)
    have hs : HasFDerivAt (fun u : E => (u,p)) (ContinuousLinearMap.inl ℝ E P) u := by
      simpa only [ContinuousLinearMap.inl,id_eq] using
        (hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const p u)
    have hleft := ev.hasFDerivAt.comp u ((hH.differentiable (by simp)).differentiableAt.hasFDerivAt.comp u hs)
    have hright := (evP.comp evE).hasFDerivAt.comp u
      ((hK.differentiable (by simp)).differentiableAt.hasFDerivAt)
    have he : (fun u => ev (H (u,p))) = fun u => (evP.comp evE) (K u) := by
      funext u
      exact ih u (Fin.tail a)
    have hf : ev.comp ((fderiv ℝ H (u,p)).comp (ContinuousLinearMap.inl ℝ E P)) =
        (evP.comp evE).comp (fderiv ℝ K u) := by
      rw [←hleft.fderiv,←hright.fderiv]
      exact congrArg (fun f => fderiv ℝ f u) he
    have hv := congrArg (fun L => L (a 0)) hf
    simpa only [Nat.add_succ,directions,iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,
      ContinuousMultilinearMap.apply_apply,H,K,ev,evE,evP] using hv

end DirichletWeylBound.ProductMixedJetIdentity
