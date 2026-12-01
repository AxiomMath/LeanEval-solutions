module

public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfLead

/-!
# Linear independence of the root-element operators `pinnedE α` (exceptional residue, T-act)

Distinct roots give operators shifting `labelWt` by distinct amounts, hence linearly independent.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcSmall.Fpf

variable {τ : Tag} {K : Type} [Field K]

theorem pinnedE_linearIndependent {ι : Type*} [Fintype ι] (r : ι → (Fin τ.rank → ℤ))
    (hr : Function.Injective r) (hroot : ∀ i, IsRoot τ (r i)) :
    LinearIndependent K (fun i => pinnedE τ K (r i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i₀
  obtain ⟨a, b, hab⟩ := pinnedE_ne_zero (τ := τ) (K := K) (r i₀)
  have h1 := congrArg (fun A : Module.End K (RootModule τ K) => A (Finsupp.single b 1) a) hg
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finset_sum,
    Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, LinearMap.zero_apply,
    Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [Finset.sum_eq_single i₀] at h1
  · exact (mul_eq_zero.1 h1).resolve_right hab
  · intro j _ hj
    by_cases h0 : pinnedE τ K (r j) (Finsupp.single b 1) a = 0
    · rw [h0, mul_zero]
    · exfalso
      have e1 := pinnedE_entry (hroot j) h0
      have e2 := pinnedE_entry (hroot i₀) hab
      exact hj (hr (by rw [e1] at e2; simpa using e2))
  · intro h; exact absurd (Finset.mem_univ _) h

end CFSG.LeanEval.Ore.ExcResidue
