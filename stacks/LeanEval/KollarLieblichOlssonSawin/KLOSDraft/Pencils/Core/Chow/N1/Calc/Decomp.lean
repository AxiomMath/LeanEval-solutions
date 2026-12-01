module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Forms

set_option maxSynthPendingDepth 3

/-!
# Decomposition of forms over `Ω` as `formOf c + (J_t ⊗ Ω)`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology

universe u

namespace KLOS.Chow.N1.Calc

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {m : ℕ}

/-- Every degree-`t` form over `Ω` is `formOf c` plus an `Ω`-combination of (the images of) elements
of `J_t`. -/
theorem exists_decomp (ι : X ⟶ PS m k) (t : ℕ) (Ω : Type u) [CommRing Ω] [Algebra k Ω]
    (F : Poly m Ω) (hF : F.IsHomogeneous t) :
    ∃ c : Fin (Mt ι t) → Ω,
      ∃ G ∈ Submodule.span Ω ((fun h : Vt m t k => MvPolynomial.map (algebraMap k Ω) (h : Poly m k)) ''
        (Jt ι t : Set (Vt m t k))), F = formOf ι t Ω c + G := by
  let S := Submodule.span Ω ((fun h : Vt m t k => MvPolynomial.map (algebraMap k Ω) (h : Poly m k)) ''
        (Jt ι t : Set (Vt m t k)))
  let T : Submodule Ω (Poly m Ω) :=
    { carrier := {F | ∃ c : Fin (Mt ι t) → Ω, ∃ G ∈ S, F = formOf ι t Ω c + G}
      zero_mem' := ⟨0, 0, S.zero_mem, by simp [formOf_zero]⟩
      add_mem' := by
        rintro _ _ ⟨c, G, hG, rfl⟩ ⟨c', G', hG', rfl⟩
        exact ⟨c + c', G + G', S.add_mem hG hG', by rw [formOf_add]; ring⟩
      smul_mem' := by
        rintro a _ ⟨c, G, hG, rfl⟩
        refine ⟨a • c, a • G, S.smul_mem a hG, ?_⟩
        rw [formOf_smul, smul_add, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul] }
  have hmono : ∀ d : Fin (m + 1) →₀ ℕ, d.degree = t →
      (MvPolynomial.monomial d (1 : Ω)) ∈ T := by
    intro d hd
    have hv : (MvPolynomial.monomial d (1 : k) : Poly m k) ∈ Vt m t k := by
      rw [Vt, MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_monomial _ (by simpa using hd)
    have hmem : (⟨_, hv⟩ : Vt m t k) ∈ Jt ι t ⊔ Wt ι t := by
      rw [(isCompl_Wt ι t).sup_eq_top]; trivial
    obtain ⟨j, hj, w, hw, hjw⟩ := Submodule.mem_sup.1 hmem
    have hjw' : (MvPolynomial.monomial d (1 : k) : Poly m k) = (j : Poly m k) + (w : Poly m k) := by
      have := congrArg Subtype.val hjw
      simpa using this.symm
    have h1 : MvPolynomial.map (algebraMap k Ω) (j : Poly m k) ∈ S :=
      Submodule.subset_span ⟨j, hj, rfl⟩
    have h2 : MvPolynomial.map (algebraMap k Ω) (w : Poly m k) =
        formOf ι t Ω (fun i => algebraMap k Ω ((bW ι t).repr ⟨w, hw⟩ i)) := by
      have hsum := (bW ι t).sum_repr ⟨w, hw⟩
      have := congrArg (fun x : Wt ι t => ((x : Vt m t k) : Poly m k)) hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      conv_lhs => rw [← this]
      simp [formOf, map_sum, MvPolynomial.smul_eq_C_mul]
    refine ⟨fun i => algebraMap k Ω ((bW ι t).repr ⟨w, hw⟩ i), _, h1, ?_⟩
    have := congrArg (MvPolynomial.map (algebraMap k Ω)) hjw'
    rw [MvPolynomial.map_monomial, map_add, h2] at this
    simpa [add_comm] using this
  have hFT : F ∈ T := by
    rw [F.as_sum]
    refine T.sum_mem fun d hd => ?_
    have hdeg : d.degree = t := by
      have := hF (MvPolynomial.mem_support_iff.1 hd)
      rw [Finsupp.degree_eq_weight_one]; exact this
    have : MvPolynomial.monomial d (F.coeff d) = F.coeff d • MvPolynomial.monomial d (1 : Ω) := by
      rw [MvPolynomial.smul_monomial]; simp
    rw [this]
    exact T.smul_mem _ (hmono d hdeg)
  exact hFT

end KLOS.Chow.N1.Calc

end
