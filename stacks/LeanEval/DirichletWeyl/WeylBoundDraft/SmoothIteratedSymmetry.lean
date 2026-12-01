module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SmoothIteratedSymmetry
open scoped ContDiff
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def directional (v : E) (f : E → G) : E → G := fun x => fderiv ℝ f x v

def along : List E → (E → G) → E → G
  | [], f => f
  | v::vs, f => directional v (along vs f)

lemma contDiff_directional {f : E → G} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (directional v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma contDiff_along {f : E → G} (hf : ContDiff ℝ ∞ f) (l : List E) :
    ContDiff ℝ ∞ (along l f) := by
  induction l with
  | nil => exact hf
  | cons v vs ih => exact contDiff_directional ih v

lemma directional_comm {f : E → G} (hf : ContDiff ℝ ∞ f) (v w : E) :
    directional v (directional w f) = directional w (directional v f) := by
  funext x
  have hs : IsSymmSndFDerivAt ℝ f x := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have he (a : E) := (ContinuousLinearMap.apply ℝ G a).hasFDerivAt.comp x
    ((hfd.differentiable (by simp)).differentiableAt.hasFDerivAt)
  change (fderiv ℝ ((ContinuousLinearMap.apply ℝ G w) ∘ fderiv ℝ f) x) v =
    (fderiv ℝ ((ContinuousLinearMap.apply ℝ G v) ∘ fderiv ℝ f) x) w
  rw [(he w).fderiv,(he v).fderiv]
  exact hs v w

/-- Schwarz's theorem suffices for arbitrary finite reordering of smooth
real directional derivatives; analyticity is not assumed. -/
theorem along_perm {f : E → G} (hf : ContDiff ℝ ∞ f) {l l' : List E}
    (h : l.Perm l') : along l f = along l' f := by
  induction h with
  | nil => rfl
  | cons v h ih => exact congrArg (directional v) ih
  | swap v w l => exact directional_comm (contDiff_along hf l) w v
  | trans h h' ih ih' => exact ih.trans ih'

lemma along_ofFn {f : E → G} (hf : ContDiff ℝ ∞ f) (n : ℕ) (v : Fin n → E) (x : E) :
    along (List.ofFn v) f x = iteratedFDeriv ℝ n f x v := by
  induction n generalizing x with
  | zero => simp [List.ofFn_zero,along,iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [List.ofFn_succ]
    change (fderiv ℝ (along (List.ofFn (Fin.tail v)) f) x) (v 0) = _
    have he : along (List.ofFn (Fin.tail v)) f =
        fun y => iteratedFDeriv ℝ n f y (Fin.tail v) := by
      funext y
      exact ih (Fin.tail v) y
    rw [he,iteratedFDeriv_succ_apply_left]
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) G (Fin.tail v)
    have hjet : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := hf.iteratedFDeriv_right (by simp)
    have hd := ev.hasFDerivAt.comp x ((hjet.differentiable (by simp)).differentiableAt.hasFDerivAt)
    change (fderiv ℝ (ev ∘ iteratedFDeriv ℝ n f) x) (v 0) = _
    rw [hd.fderiv]
    rfl

/-- Full iterated real derivatives of a smooth map are symmetric. -/
theorem comp_perm {f : E → G} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : E)
    (v : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  rw [←along_ofFn hf,←along_ofFn hf]
  exact congrFun (along_perm hf (σ.ofFn_comp_perm v)) x

end DirichletWeylBound.SmoothIteratedSymmetry
