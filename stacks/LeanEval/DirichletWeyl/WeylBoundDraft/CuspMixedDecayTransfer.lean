module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CuspMixedDecayTransfer
open Filter Set
open scoped Topology

lemma mixed_eq {F G : ℝ×ℝ→ℂ} (he : ∀x y : ℝ,0<y →F (x,y)=G (x,y))
    (h k : ℕ) (x : ℝ) {y : ℝ} (hy : 0<y) :
    iteratedDeriv h (fun a => iteratedDeriv k (fun b => F (a,b)) y) x=
      iteratedDeriv h (fun a => iteratedDeriv k (fun b => G (a,b)) y) x := by
  congr 2
  funext a
  apply Filter.EventuallyEq.iteratedDeriv_eq k
  filter_upwards [isOpen_Ioi.mem_nhds hy] with b hb
  exact he a b hb

lemma shift (F : ℝ×ℝ→ℂ) (a : ℝ) (h k : ℕ) (x y : ℝ) :
    iteratedDeriv h (fun t => iteratedDeriv k (fun b => F (t+a,b)) y) x=
      iteratedDeriv h (fun t => iteratedDeriv k (fun b => F (t,b)) y) (x+a) := by
  exact congrFun (iteratedDeriv_comp_add_const h (fun v => iteratedDeriv k (fun b => F (v,b)) y) a) x

end DirichletWeylBound.CuspMixedDecayTransfer
