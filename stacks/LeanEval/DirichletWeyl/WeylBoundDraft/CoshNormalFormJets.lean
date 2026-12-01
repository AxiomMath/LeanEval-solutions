module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLocalizedBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex
open scoped ContDiff
namespace DirichletWeylBound.CoshNormalFormJets
open CoshNormalForm CoshLocalizedBounds

/-- Every normal-form derivative is a finite linear combination of actual amplitude derivatives.
The coefficient functions depend only on the fixed normal-form coordinate and cutoff. -/
theorem exists_linear_formula (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℝ → ℂ) (k : ι → ℕ),
      (∀ i, k i≤n) ∧ (∀ i, ContDiff ℝ ∞ (a i)) ∧
      ∀ (g : ℝ → ℂ), ContDiff ℝ ∞ g → ∀ u,
        iteratedDeriv n (localized g) u = ∑ i, a i u*iteratedDeriv (k i) g (invCoord u) := by
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => multiplier,fun _ => 0,by simp,
      fun _ => multiplier.smooth ⊤,?_⟩
    intro g hg u
    simp [localized_eq_multiplier]
  | succ n ih =>
    obtain ⟨ι,hι,a,k,hk,ha,he⟩ := ih
    let _ := hι
    let b : ι ⊕ ι → ℝ → ℂ := Sum.elim (fun i => deriv (a i))
      (fun i u => a i u*(jacobian u : ℂ))
    let r : ι ⊕ ι → ℕ := Sum.elim k (fun i => k i+1)
    refine ⟨ι ⊕ ι,inferInstance,b,r,?_,?_,?_⟩
    · intro i
      cases i with
      | inl i => exact (hk i).trans (Nat.le_succ n)
      | inr i => exact Nat.succ_le_succ (hk i)
    · intro i
      cases i with
      | inl i => exact (contDiff_infty_iff_deriv.mp (ha i)).2
      | inr i => exact (ha i).mul (Complex.ofRealCLM.contDiff.comp contDiff_jacobian)
    · intro g hg u
      have hid : iteratedDeriv n (localized g) =
          fun u => ∑ i, a i u*iteratedDeriv (k i) g (invCoord u) := funext (he g hg)
      rw [iteratedDeriv_succ,hid]
      have hd (i : ι) : HasDerivAt
          (fun u => a i u*iteratedDeriv (k i) g (invCoord u))
          (deriv (a i) u*iteratedDeriv (k i) g (invCoord u)+
            a i u*((jacobian u : ℂ)*iteratedDeriv (k i+1) g (invCoord u))) u := by
        have hg' := ((hg.differentiable_iteratedDeriv (k i) (by exact_mod_cast ENat.natCast_lt_top (k i)) (invCoord u)).hasDerivAt).scomp u
          (hasDerivAt_invCoord u)
        have hg'' : HasDerivAt (fun u => iteratedDeriv (k i) g (invCoord u))
            ((jacobian u : ℂ)*iteratedDeriv (k i+1) g (invCoord u)) u := by
          simpa only [Function.comp_def,iteratedDeriv_succ,Complex.real_smul] using hg'
        exact ((ha i).differentiable (by simp) u).hasDerivAt.mul hg''
      rw [(HasDerivAt.fun_sum (fun i _ => hd i)).deriv,Fintype.sum_sum_type]
      simp only [b,r,Sum.elim_inl,Sum.elim_inr]
      rw [Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Point evaluation eliminates the coordinate from the finite formula. -/
theorem exists_zero_formula (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (k : ι → ℕ),
      (∀ i, k i≤n) ∧ ∀ (g : ℝ → ℂ), ContDiff ℝ ∞ g →
        iteratedDeriv n (localized g) 0 = ∑ i, a i*iteratedDeriv (k i) g 0 := by
  obtain ⟨ι,hι,a,k,hk,ha,he⟩ := exists_linear_formula n
  refine ⟨ι,hι,fun i => a i 0,k,hk,?_⟩
  intro g hg
  simpa [invCoord] using he g hg 0

end DirichletWeylBound.CoshNormalFormJets
