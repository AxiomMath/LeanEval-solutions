module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Ring.Units

set_option maxSynthPendingDepth 3

/-!
# A linear map between rank-one free modules sending a generator to a generator is bijective
-/

@[expose] public noncomputable section

namespace KLOS.Pencil.ParamCurve

theorem bijective_of_generator {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (θ : M →+ N) (hθ : ∀ (c : R) (m : M), θ (c • m) = c • θ m)
    (e : M) (a : N) (b : M) (he : Function.Bijective (fun c : R => c • e))
    (ha : Function.Bijective (fun c : R => c • a)) (hba : θ b = a) : Function.Bijective θ := by
  obtain ⟨v, hv⟩ := he.2 b
  obtain ⟨u, hu⟩ := ha.2 (θ e)
  simp only at hv hu
  have h1 : (v * u) • a = (1 : R) • a := by
    rw [one_smul, mul_smul, hu, ← hθ, hv, hba]
  have h2 : v * u = 1 := ha.1 h1
  constructor
  · intro m m' hmm
    obtain ⟨c, rfl⟩ := he.2 m
    obtain ⟨c', rfl⟩ := he.2 m'
    simp only at hmm ⊢
    rw [hθ, hθ, ← hu, smul_smul, smul_smul] at hmm
    have h3 := ha.1 hmm
    have : c = c' := by
      calc c = c * (u * v) := by rw [mul_comm u v, h2, mul_one]
        _ = c' * (u * v) := by
          rw [← mul_assoc, ← mul_assoc, h3]
        _ = c' := by rw [mul_comm u v, h2, mul_one]
    rw [this]
  · intro n
    obtain ⟨c, rfl⟩ := ha.2 n
    refine ⟨(c * v) • e, ?_⟩
    rw [hθ, ← hu, smul_smul, mul_assoc, h2, mul_one]

end KLOS.Pencil.ParamCurve

end
