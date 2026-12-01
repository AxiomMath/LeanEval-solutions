module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimitiveRowConvolution
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePeriodicSums

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PeriodicRowLFunction
open Complex PrimitiveRowSeries PrimitiveRowConvolution

/-- The actual finite sum over the second residue of a periodic row kernel. -/
def mass (q : ℕ+) (K : ZMod q → ZMod q → ℂ) (c : ZMod q) : ℂ := ∑ d : ZMod q,K c d

lemma sum_row (q c : ℕ+) (K : ZMod q → ZMod q → ℂ) :
    (∑ d : Fin ((c:ℕ)*(q:ℕ)),K (c:ZMod q) (d.val:ZMod q))=(c:ℂ)*mass q K (c:ZMod q) := by
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ=>K (c:ZMod q) (n:ZMod q))]
  rw [Nat.mul_comm]
  rw [FinitePeriodicSums.sum_range_multiple (fun d=>K (c:ZMod q) (d:ZMod q)) (q:ℕ) (c:ℕ)]
  · rw [mass,←FinitePeriodicSums.sum_zmod_val (q:ℕ)]
    simp only [ZMod.natCast_zmod_val,nsmul_eq_mul]
  · intro n
    simp only [Nat.cast_add,ZMod.natCast_self,add_zero]

lemma sum_term (q c : ℕ+) (K : ZMod q → ZMod q → ℂ) (w : ℂ) :
    (∑ d : Fin ((c:ℕ)*(q:ℕ)),term q K w c d.val)=mass q K (c:ZMod q)*(c:ℂ)^(-(w-1)) := by
  simp only [term,←Finset.sum_mul]
  rw [sum_row]
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast c.ne_zero
  have he : -(w-1)=(1:ℂ)+(-w) := by ring
  rw [he,cpow_add _ _ hc,cpow_one]
  ring

/-- The unrestricted row series is the genuine continued periodic L-function at w-1. -/
lemma full_eq_LFunction (q : ℕ+) (K : ZMod q → ZMod q → ℂ) {w : ℂ} (hw : 2 < w.re) :
    full q K w=ZMod.LFunction (mass q K) (w-1) := by
  rw [full_eq_fiberwise q K hw,LFunction_eq_pnat q (mass q K) (by simpa using (show 1 < w.re-1 by linarith))]
  apply tsum_congr
  intro c
  exact sum_term q c K w

/-- Exact arithmetic L-ratio for a unit-scaling eigenkernel on its original convergence region. -/
lemma primitive_eq_LFunction_div (q : ℕ+) (K : ZMod q → ZMod q → ℂ)
    (ψ : DirichletCharacter ℂ q)
    (hK : ∀ a c d : ZMod q,K (a*c) (a*d)=ψ a*K c d)
    {w : ℂ} (hw : 2 < w.re) :
    primitive q K w=ZMod.LFunction (mass q K) (w-1)/ψ.LFunction w := by
  have hψ : ψ.LFunction w ≠ 0 := by
    rw [ψ.LFunction_eq_LSeries (by linarith)]
    exact ψ.LSeries_ne_zero_of_one_lt_re (by linarith)
  apply (eq_div_iff hψ).mpr
  rw [mul_comm,LFunction_mul_primitive q K ψ hK hw,full_eq_LFunction q K hw]

end DirichletWeylBound.PeriodicRowLFunction
