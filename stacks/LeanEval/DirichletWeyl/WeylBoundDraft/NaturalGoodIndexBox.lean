module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalDyadicIndices
public import Mathlib.Order.Interval.Finset.Nat

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.NaturalGoodIndexBox
open PhysicalDyadicIndices

/-- An explicit finite triple index box; the later natural constraints filter this box exactly. -/
def box (R : ℕ) : Finset Scale := ((Finset.Iic R) ×ˢ (Finset.Iic R)) ×ˢ (Finset.Iic R)

lemma mem_box {R : ℕ} {s : Scale} : s∈box R ↔ (s.1.1≤R ∧ s.1.2≤R) ∧ s.2≤R := by
  simp only [box,Finset.mem_product,Finset.mem_Iic]

lemma mem_box_of_pow_le {R : ℕ} {s : Scale}
    (h0 : 2^s.1.1≤R) (h1 : 2^s.1.2≤R) (h2 : 2^s.2≤R) : s∈box R := by
  exact mem_box.mpr ⟨⟨(Nat.lt_two_pow_self (n:=s.1.1)).le.trans h0,(Nat.lt_two_pow_self (n:=s.1.2)).le.trans h1⟩,
    (Nat.lt_two_pow_self (n:=s.2)).le.trans h2⟩

end DirichletWeylBound.NaturalGoodIndexBox
