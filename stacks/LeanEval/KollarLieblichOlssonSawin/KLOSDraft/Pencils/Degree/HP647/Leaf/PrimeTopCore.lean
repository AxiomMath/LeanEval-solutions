module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.ImageDim

set_option maxSynthPendingDepth 3

/-!
# `imageDim_core` for the whole scheme (`U0 = X`)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing
open Stacks.ModuleStalk Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open Stacks.ImmersionEvaluationSurjective KLOS.Gen

universe u

namespace KLOS.HP647.Leaf

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
  [LocallyOfFiniteType f] {M : X.Modules} [Stacks.Ample.IsInvertibleModule X M] {N : ℕ}
  (b : Fin (N + 1) → Γ(M, ⊤))

theorem imageDim_core_top (hgen : GeneratesStalks b)
    (hφ : SurjectiveOnStalks (toPolynomialModel b hgen f))
    (r : ℕ) (hr : (r : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    ∃ (i : Fin (N + 1)) (hi : genericPoint X ∈ nvOpen M (b i)),
      ∃ (j : Fin r → Fin (N + 1)),
        letI := functionFieldAlgebra f
        AlgebraicIndependent k (fun a => X.presheaf.germ (nvOpen M (b i)) (genericPoint X) hi
          (ratio b i (j a))) := by
  letI := functionFieldAlgebra f
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks b hgen (genericPoint X)
  refine ⟨i, hi, ?_⟩
  let germX := X.presheaf.germ (nvCover b i) (genericPoint X) hi
  let gX : {j : Fin (N + 1) // j ≠ i} → X.functionField := fun j => germX (ratio b i j.1)
  have hmem : ∀ r' : MvPolynomial {j : Fin (N + 1) // j ≠ i} k,
      MvPolynomial.eval₂Hom (baseGerm f (genericPoint X)) (fun j => gX j) r' ∈
        Algebra.adjoin k (Set.range gX) := by
    intro r'
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨r', rfl⟩
  have hS : ∀ a : X.functionField, ∃ u ∈ Algebra.adjoin k (Set.range gX),
      ∃ v ∈ Algebra.adjoin k (Set.range gX), v ≠ 0 ∧ a * v = u := by
    intro a
    obtain ⟨p, q, hq, hpq⟩ := exists_frac_of_surjectiveOnStalks b hgen f hφ hi a
    exact ⟨_, hmem p, _, hmem q, hq.ne_zero, hpq⟩
  obtain ⟨e, heS, hind⟩ := exists_algebraicIndependent_of_frac (k := k)
    (K := X.functionField) (Set.range gX) hS r (le_trdeg_functionField f r hr)
  choose j hj using fun a => heS a
  refine ⟨fun a => (j a).1, ?_⟩
  have : (fun a => X.presheaf.germ (nvOpen M (b i)) (genericPoint X) hi (ratio b i (j a).1)) = e :=
    funext hj
  rw [this]
  exact hind

end KLOS.HP647.Leaf

end
