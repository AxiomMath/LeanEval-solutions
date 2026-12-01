module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.FiniteFiltrationBasis

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Bases from discrete valuation filtrations

A dimension-one filtration defined by a discrete valuation yields a basis with pairwise distinct integer valuations.
-/

namespace ChowlaAndTwinPrimeOverFqT
open scoped WithZero Classical
open WithZero
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- An integral valuation lying in one discrete step equals its upper endpoint. -/
theorem eq_exp_of_le_of_not_le_pred {x : ℤᵐ⁰} {a : ℤ}
    (hup : x≤ exp a) (hlo : ¬x≤ exp (a-1)) : x=exp a := by
  have hx : x≠0 := by
    intro h
    apply hlo
    rw [h]
    exact zero_le
  have hu : log x≤ a := (log_le_iff_le_exp hx).mpr hup
  have hl : a-1< log x := lt_of_not_ge (fun h => hlo ((log_le_iff_le_exp hx).mp h))
  have he : log x=a := by omega
  exact (exp_log hx).symm.trans (congrArg exp he)

/-- A dimension-one filtration defined by a genuine discrete valuation yields a basis
with distinct integer valuations; no basis-existence certificate is assumed. -/
theorem exists_basis_distinct_valuation_of_filtration
    (v : Valuation K ℤᵐ⁰) (R : Submodule k K) [FiniteDimensional k R]
    (V : ℕ → Submodule k R) (n : ℕ)
    (hzero : V 0=⊥) (htop : V n=⊤)
    (hmono : ∀ j< n, V j≤ V (j+1))
    (hdim : ∀ j< n, Module.finrank k (V (j+1))≤ Module.finrank k (V j)+1)
    (hmem : ∀ j≤ n, ∀ x : R, x∈V j ↔ v (x : K)≤ exp ((j : ℤ)-1)) :
    ∃ (b : Module.Basis (Fin (Module.finrank k R)) k R)
      (order : Fin (Module.finrank k R) → ℤ),
      Function.Injective order ∧ (∀ i, 0≤ order i ∧ order i<(n : ℤ)) ∧
      ∀ i, v (b i : K)=exp (order i) := by
  obtain ⟨b,level,hinj,hentry⟩ := exists_basis_distinct_filtration_levels V n
    hzero htop hmono hdim
  refine ⟨b,fun i => ((level i).val : ℤ),?_,?_,?_⟩
  · intro i j h
    change ((level i).val : ℤ)=((level j).val : ℤ) at h
    apply hinj
    apply Fin.ext
    exact_mod_cast h
  · intro i
    change 0≤((level i).val : ℤ) ∧ ((level i).val : ℤ)<(n : ℤ)
    exact ⟨Int.natCast_nonneg _,by exact_mod_cast (level i).isLt⟩
  · intro i
    apply eq_exp_of_le_of_not_le_pred
    · have h := (hmem ((level i).val+1) (by omega) (b i)).mp (hentry i).1
      simpa using h
    · exact fun h => (hentry i).2 ((hmem (level i).val (by omega) (b i)).mpr h)

end ChowlaAndTwinPrimeOverFqT
