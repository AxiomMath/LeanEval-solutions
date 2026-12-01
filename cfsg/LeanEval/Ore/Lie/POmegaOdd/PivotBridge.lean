module

public import LeanEval.Ore.Lie.POmegaOdd.SpinKer
public import LeanEval.Ore.Lie.POmegaOdd.Act
public import LeanEval.Ore.Lie.POmegaOdd.SpinRank1
public import CFSG.ClassicalInvolution.Orders.OrthogonalCount

/-!
# Bridge facts about `spinKer` used by `exists_pivot` (statements; proofs by the spinor worker)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin

variable {K : Type} [Field K] [Finite K]

/-- (D) elements of `SpinKer` have determinant `1`. -/
theorem spinKer_det_one (h2 : (2 : K) ≠ 0) (n : ℕ) {g : GL (Ix n) K} (hg : g ∈ spinKer h2 n) :
    (g : Matrix (Ix n) (Ix n) K).det = 1 :=
  det_of_mem_spinKer h2 hg

/-- (S) rank 1 (dim 3): for `g ∈ SpinKer_1` and a singular `e` with `B(ge,e) ≠ 0`,
`-B(ge,e)` is a square. (Proof idea: `u = ge - e` has `Q u = -B(ge,e)`, the reflection `r_u` sends
`ge` to `e`, so `r_u g` fixes `e`; the stabiliser of `e` in `O₃` with `det = -1` has spinor norm a
square.) -/
theorem spinKer_rank1_square (h2 : (2 : K) ≠ 0) {g : GL (Ix 1) K} (hg : g ∈ spinKer h2 1)
    {e : Ix 1 → K} (he : StatedQuadOdd 1 K e = 0) (hne : Bf (act g e) e ≠ 0) :
    IsSquare (-Bf (act g e) e) := by
  letI : Invertible (2 : K) := invertibleOfNonzero h2
  have hQ0 : (e1 0 : Ix 1 → K) ≠ 0 := fun h => by
    have := congrFun h r1e
    simp [e1] at this
  have he0 : e ≠ 0 := fun h => hne (by rw [h]; simpa using Bf_smul_right (0 : K) (act g 0) 0)
  have hQe1 : quadOdd 1 K (e1 0) = 0 := by
    rw [quadOdd_apply', r1_Q]
    simp [e1, single_r1]
  obtain ⟨k, hk, hke⟩ := CFSG.ClassicalInvolution.exists_mem_orthogonalGroup_apply_eq_of_nondegenerate
    (nondegenerate_polarBilin_quadOdd 1 K h2) (x := e) (y := e1 0)
    (by rw [quadOdd_apply']; exact he) hQe1 he0 hQ0
  set kk := (ogEquiv 1).symm ⟨k, hk⟩ with hkk
  have hact : ∀ y, act kk.1 y = k y := fun y => act_symm_ogEquiv 1 ⟨k, hk⟩ y
  have hg' := spinKer_conj h2 1 kk.2 hg
  have h1 : act (kk.1 * g * kk.1⁻¹) (e1 0) = act kk.1 (act g e) := by
    rw [act_mul, act_mul]
    have : act kk.1⁻¹ (e1 0) = e := by rw [← hke, ← hact, act_inv_act]
    rw [this]
  have h3 := r1_core h2 hg' (by
    rw [h1, ← hke, ← hact, Bf_act_of_mem kk.2]; exact hne)
  rwa [h1, ← hke, ← hact, Bf_act_of_mem kk.2] at h3

end CFSG.LeanEval.Ore
