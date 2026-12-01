module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.IndexTwo
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.NilpotentSplit

/-!
# A unipotent matrix is a product of two index-2 unipotents (node `w-unip2`, W5)

Over any field. Proof: Jordan decomposition `u = ⊕ J_k`; `J_k` is conjugate to
`E_odd E_even` with `E_odd = 1 + Σ_{i even} e_{i-1,i}`, `E_even = 1 + Σ_{i odd ≥ 3} e_{i-1,i}`
(the product is `1 + N + Σ_{i even} e_{i-1,i+1}`, a regular unipotent). Closed form of the adapted basis
of a cyclic block `K[X]/(X^k)` (`N = X`, `u = 1 + X`): `b_j = X^{k-j} (1+X)^{⌊(j-1)/2⌋}`,
`j = 1..k`; then `N b_j = b_{j-1} + [j odd, j ≥ 3] b_{j-2}`.
-/

public section

namespace NikolovSegal.Quasisimple.Width

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- **W5.** Every unipotent matrix is a product of two matrices of index 2. -/
theorem unipotent_eq_mul_indexTwo (u : Matrix ι ι K) (hu : IsNilpotent (u - 1)) :
    ∃ a b : Matrix ι ι K, IndexTwo a ∧ IndexTwo b ∧ u = a * b := by
  set φ := Matrix.toLinAlgEquiv' (R := K) (n := ι) with hφ
  obtain ⟨A, B, hA, hB, hAB⟩ := nilpotent_split (φ (u - 1)) (hu.map φ)
  have key : u - 1 = φ.symm A + φ.symm B + φ.symm A * φ.symm B := by
    rw [← map_mul, ← map_add, ← map_add, ← hAB]; simp
  refine ⟨1 + φ.symm A, 1 + φ.symm B, ?_, ?_, ?_⟩
  · unfold IndexTwo
    rw [add_sub_cancel_left, ← map_mul, hA, map_zero]
  · unfold IndexTwo
    rw [add_sub_cancel_left, ← map_mul, hB, map_zero]
  · have : u = 1 + (u - 1) := by abel
    rw [this, key]; noncomm_ring

/-- A unipotent element of `SL_ι(K)`, `|ι| ≥ 3`, is a product of four commutators. -/
theorem isCommProd_four_of_unipotent (hι : 3 ≤ Fintype.card ι) (u : SpecialLinearGroup ι K)
    (hu : IsNilpotent ((u : Matrix ι ι K) - 1)) : IsCommProd 4 u := by
  obtain ⟨a, b, ha, hb, hab⟩ := unipotent_eq_mul_indexTwo (u : Matrix ι ι K) hu
  have : u = slOfIndexTwo a ha * slOfIndexTwo b hb := by
    apply Subtype.ext
    exact hab
  rw [this]
  exact (isCommProd_two_of_indexTwo hι _ ha).mul (isCommProd_two_of_indexTwo hι _ hb)

end NikolovSegal.Quasisimple.Width
