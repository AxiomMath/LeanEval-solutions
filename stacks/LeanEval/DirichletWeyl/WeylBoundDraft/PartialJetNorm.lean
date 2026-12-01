module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedJetNorm
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PartialJetNorm
open scoped ContDiff
variable {P A G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Exact restriction of full derivatives to the first coordinate. -/
theorem slice_eq {F : P × A → G} (hF : ContDiff ℝ ∞ F) (n : ℕ) (p : P) (a : A) :
    iteratedFDeriv ℝ n (fun p => F (p,a)) p =
      (iteratedFDeriv ℝ n F (p,a)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inl ℝ P A) := by
  let H : P × A → G := fun z => F (z+(0,a))
  have hH : ContDiff ℝ ∞ H := hF.comp (contDiff_id.add contDiff_const)
  have he := (ContinuousLinearMap.inl ℝ P A).iteratedFDeriv_comp_right hH p (by simp : (n : ℕ∞ω) ≤ ∞)
  have heH : iteratedFDeriv ℝ n H (p,0) = iteratedFDeriv ℝ n F (p,a) := by
    simpa only [H, Prod.mk_add_mk, add_zero, zero_add] using iteratedFDeriv_comp_add_right n (0,a) (p,0) (f := F)
  have hcomp : H ∘ ContinuousLinearMap.inl ℝ P A = fun p => F (p,a) := by
    funext p
    simp [H]
  rw [hcomp] at he
  change iteratedFDeriv ℝ n (fun p => F (p,a)) p =
    (iteratedFDeriv ℝ n H (p,0)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inl ℝ P A) at he
  rw [heH] at he
  exact he

/-- Restricting derivative directions to one coordinate does not increase their operator norm. -/
theorem norm_slice_le {F : P × A → G} (hF : ContDiff ℝ ∞ F) (n : ℕ) (p : P) (a : A) :
    ‖iteratedFDeriv ℝ n (fun p => F (p,a)) p‖ ≤ ‖iteratedFDeriv ℝ n F (p,a)‖ := by
  rw [slice_eq hF n p a]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  calc
    _ ≤ ‖iteratedFDeriv ℝ n F (p,a)‖ * ∏ _i : Fin n, (1 : ℝ) := by
      gcongr
      exact ContinuousLinearMap.norm_inl_le_one ℝ P A
    _ = _ := by simp

/-- Exact restriction of full derivatives to the second coordinate. -/
theorem slice_snd_eq {F : P × A → G} (hF : ContDiff ℝ ∞ F) (n : ℕ) (p : P) (a : A) :
    iteratedFDeriv ℝ n (fun a => F (p,a)) a =
      (iteratedFDeriv ℝ n F (p,a)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ P A) := by
  let H : P × A → G := fun z => F (z+(p,0))
  have hH : ContDiff ℝ ∞ H := hF.comp (contDiff_id.add contDiff_const)
  have he := (ContinuousLinearMap.inr ℝ P A).iteratedFDeriv_comp_right hH a (by simp : (n : ℕ∞ω) ≤ ∞)
  have heH : iteratedFDeriv ℝ n H (0,a) = iteratedFDeriv ℝ n F (p,a) := by
    simpa only [H, Prod.mk_add_mk, add_zero, zero_add] using iteratedFDeriv_comp_add_right n (p,0) (0,a) (f := F)
  have hcomp : H ∘ ContinuousLinearMap.inr ℝ P A = fun a => F (p,a) := by
    funext a
    simp [H]
  rw [hcomp] at he
  change iteratedFDeriv ℝ n (fun a => F (p,a)) a =
    (iteratedFDeriv ℝ n H (0,a)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ P A) at he
  rw [heH] at he
  exact he

theorem norm_slice_snd_le {F : P × A → G} (hF : ContDiff ℝ ∞ F) (n : ℕ) (p : P) (a : A) :
    ‖iteratedFDeriv ℝ n (fun a => F (p,a)) a‖ ≤ ‖iteratedFDeriv ℝ n F (p,a)‖ := by
  rw [slice_snd_eq hF n p a]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  calc
    _ ≤ ‖iteratedFDeriv ℝ n F (p,a)‖ * ∏ _i : Fin n, (1 : ℝ) := by
      gcongr
      exact ContinuousLinearMap.norm_inr_le_one ℝ P A
    _ = _ := by simp

/-- Restriction of a full derivative operator to directions in the first variable. -/
def restrictFirst (n : ℕ) : ((P × A) [×n]→L[ℝ] G) →L[ℝ] (P [×n]→L[ℝ] G) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n => ContinuousLinearMap.inl ℝ P A)

lemma norm_restrictFirst (n : ℕ) : ‖restrictFirst (P := P) (A := A) (G := G) n‖ ≤ 1 := by
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le G _).trans
  calc
    _ ≤ ∏ _i : Fin n, (1 : ℝ) := by
      gcongr
      exact ContinuousLinearMap.norm_inl_le_one ℝ P A
    _ = _ := by simp

/-- A mixed block of parameter and spatial derivatives is bounded by the full joint derivative. -/
theorem norm_mixed_le {F : P × A → G} (hF : ContDiff ℝ ∞ F) (n j : ℕ) (p : P) (a : A) :
    ‖iteratedFDeriv ℝ j (fun a => iteratedFDeriv ℝ n (fun p => F (p,a)) p) a‖ ≤
      ‖iteratedFDeriv ℝ (n+j) F (p,a)‖ := by
  let R := restrictFirst (P := P) (A := A) (G := G) n
  have he : (fun a => iteratedFDeriv ℝ n (fun p => F (p,a)) p) =
      fun a => R (iteratedFDeriv ℝ n F (p,a)) := funext (fun a => slice_eq hF n p a)
  have hfull : ContDiff ℝ ∞ (iteratedFDeriv ℝ n F) := hF.iteratedFDeriv_right (by simp)
  have hslice : ContDiff ℝ ∞ (fun a => iteratedFDeriv ℝ n F (p,a)) :=
    hfull.comp (contDiff_const.prodMk contDiff_id)
  rw [he]
  calc
    _ ≤ ‖R‖ * ‖iteratedFDeriv ℝ j (fun a => iteratedFDeriv ℝ n F (p,a)) a‖ :=
      R.norm_iteratedFDeriv_comp_left hslice.contDiffAt (by simp : (j : ℕ∞ω) ≤ ∞)
    _ ≤ 1 * ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ n F) (p,a)‖ :=
      mul_le_mul (norm_restrictFirst n) (norm_slice_snd_le hfull j p a) (norm_nonneg _) zero_le_one
    _ = _ := by rw [one_mul, MixedJetNorm.norm_nested]

end DirichletWeylBound.PartialJetNorm
