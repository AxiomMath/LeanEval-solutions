module

public import LeanEval.Ore.Sporadic.E6Two.MatSem
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Packed matrix codes represent elements of `(End k (Fin 27 →₀ k))ˣ`
-/

public section

namespace CFSG.LeanEval.Ore.E6Two

variable {k : Type*} [Field k]

/-- Entry `(a, b)` of an endomorphism of `Fin 27 →₀ k`. -/
@[expose] noncomputable def entry (g : Module.End k (Fin 27 →₀ k)) (a b : Fin 27) : k := g (Finsupp.single b 1) a

theorem entry_mul (g h : Module.End k (Fin 27 →₀ k)) (a b : Fin 27) :
    entry (g * h) a b = ∑ c : Fin 27, entry g a c * entry h c b := by
  unfold entry
  have hv : h (Finsupp.single b 1) = ∑ c : Fin 27, (h (Finsupp.single b 1) c) • Finsupp.single c (1 : k) := by
    ext d
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  conv_lhs => rw [Module.End.mul_apply, hv, map_sum]
  simp only [map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

theorem entry_one (k : Type*) [Field k] (a b : Fin 27) : entry (1 : Module.End k (Fin 27 →₀ k)) a b = if a = b then 1 else 0 := by
  unfold entry
  simp [Finsupp.single_apply, eq_comm]

/-- The code `A` represents the endomorphism `g`. -/
@[expose] def PRM (ω : k) (A : ℕ × ℕ) (g : Module.End k (Fin 27 →₀ k)) : Prop :=
  ∀ a b : Fin 27, entry g a b = val ω A a b

variable {ω : k}

theorem PRM_mul (h2 : (2 : k) = 0) (hω : ω * ω = ω + 1) {A B : ℕ × ℕ}
    {g h : Module.End k (Fin 27 →₀ k)} (hA : PRM ω A g) (hB : PRM ω B h) :
    PRM ω (mulC A B) (g * h) := by
  intro a b
  rw [entry_mul, val_mulC h2 ω hω A B a b a.2 b.2,
    ← Fin.sum_univ_eq_sum_range (fun c => val ω A a c * val ω B c b) 27]
  exact Finset.sum_congr rfl fun c _ => by rw [hA a c, hB c b]

end CFSG.LeanEval.Ore.E6Two
