module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.HyperplaneDiv

set_option maxSynthPendingDepth 3

/-!
# Existence of the hyperplane divisor (components of `KLOS.IsBasisAmple`)

For a closed immersion `ι : X → ℙ^{n-1}_K` of an integral noetherian compact scheme, the divisor
`hypDiv ι j` (a hyperplane section) is effective, `|m • D|` is base-point free for `m ≥ 1`, and the
complements of supports of members of `|m • D|` form a basis of the topology.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

universe u

namespace KLOS

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {K : Type u} [Field K] {n : ℕ}
  {ι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin n) K)} [IsClosedImmersion ι]

theorem isClosed_supp_of_linSys [CompactSpace X] [NoetherianSpace X] {j : Fin n}
    (hj : (MvPolynomial.X j : MvPolynomial (Fin n) K) ∉ pt ι (genericPoint X)) {m : ℕ}
    (E : LinSys X (m • hypDiv ι j)) : IsClosed E.1.supp := by
  have hS := IsPrincipal.finite_support E.2.2
  have hD : {y : CodimOne X | hypDiv ι j y ≠ 0}.Finite := by
    refine (finite_codimOne_mem_pt (ι := ι) (MvPolynomial.isHomogeneous_X K j) hj).subset ?_
    intro y hy
    exact (formDiv_ne_zero_iff (MvPolynomial.isHomogeneous_X K j) hj y).1 hy
  have hfin : (Function.support E.1).Finite := by
    refine (hS.union hD).subset ?_
    intro y hy
    by_cases h : hypDiv ι j y = 0
    · left
      have : (m • hypDiv ι j) y = 0 := by simp [h]
      show E.1 y - (m • hypDiv ι j) y ≠ 0
      rw [this, sub_zero]; exact hy
    · right; exact h
  exact hfin.isClosed_biUnion fun y _ => isClosed_closure

/-- The hyperplane divisor has the three properties making it ample (in the `IsBasisAmple` sense). -/
theorem exists_hyperplane_div [CompactSpace X] [NoetherianSpace X]
    (ι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin n) K)) [IsClosedImmersion ι] :
    ∃ D : Div X, D.IsEffective ∧
      (∀ m : ℕ, 1 ≤ m → ∀ x : X, ∃ E : LinSys X (m • D), x ∉ E.1.supp) ∧
      IsTopologicalBasis
        {U : Set X | ∃ m : ℕ, 1 ≤ m ∧ ∃ E : LinSys X (m • D), U = (E.1.supp)ᶜ} := by
  obtain ⟨j, hj⟩ := exists_X_notMem_pt ι (genericPoint X)
  refine ⟨hypDiv ι j, fun y => hypDiv_nonneg j y, ?_, ?_⟩
  · intro m _ x
    obtain ⟨i, hi⟩ := exists_X_notMem_pt ι x
    have hFP := notMem_pt_generic (pow_notMem_pt hi m)
    refine ⟨formLinSys ι (hX_pow i m) hFP hj, ?_⟩
    show x ∉ (formDiv ι _ (hX_pow i m)).supp
    rw [supp_formDiv _ hFP]
    exact pow_notMem_pt hi m
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨m, -, E, rfl⟩
      exact (isClosed_supp_of_linSys hj E).isOpen_compl
    · intro x O hx hO
      obtain ⟨m, F, hm, hF, hFx, hFO⟩ := exists_form_basic ι hO hx
      have hFP := notMem_pt_generic hFx
      refine ⟨_, ⟨m, hm, formLinSys ι hF hFP hj, rfl⟩, ?_, ?_⟩
      · show x ∈ (formDiv ι F hF).suppᶜ
        rw [supp_formDiv hF hFP]; exact hFx
      · intro y hy
        have : y ∈ (formDiv ι F hF).suppᶜ := hy
        rw [supp_formDiv hF hFP] at this
        exact hFO y this

end KLOS

end
