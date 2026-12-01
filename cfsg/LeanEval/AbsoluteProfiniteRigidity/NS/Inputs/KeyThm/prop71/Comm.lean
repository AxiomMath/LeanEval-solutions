module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.QMN

/-! # Commutator calculus for `prop71` (node `kt-prop71`)

Group-theoretic identities for `pcomm a b = a⁻¹ b⁻¹ a b`, `pconj x y = y⁻¹ x y`, and the bilinearity
of `pcomm` on a normal subgroup `N` with central derived subgroup. -/

public section

namespace NikolovSegal.KeyThm.Prop71

universe u

variable {G : Type u} [Group G]

theorem pcomm_mul_left (a b c : G) : pcomm (a * b) c = pconj (pcomm a c) b * pcomm b c := by
  simp only [pcomm, pconj]; group

theorem pcomm_mul_right (a b c : G) : pcomm a (b * c) = pcomm a c * pconj (pcomm a b) c := by
  simp only [pcomm, pconj]; group

theorem pcomm_mul_eq (a b : G) : a * b = b * a * pcomm a b := by
  simp only [pcomm]; group

theorem pconj_eq_mul_pcomm (a b : G) : pconj a b = a * pcomm a b := by
  simp only [pcomm, pconj]; group

theorem pcomm_one_left (a : G) : pcomm 1 a = 1 := by simp [pcomm]
theorem pcomm_one_right (a : G) : pcomm a 1 = 1 := by simp [pcomm]

theorem pconj_mul (a b c : G) : pconj (a * b) c = pconj a c * pconj b c := by
  simp only [pconj]; group

theorem pconj_inv (a c : G) : pconj a⁻¹ c = (pconj a c)⁻¹ := by
  simp only [pconj]; group

theorem pconj_pconj (a b c : G) : pconj (pconj a b) c = pconj a (b * c) := by
  simp only [pconj]; group

theorem pcomm_eq_inv_mul_pconj (a b : G) : pcomm a b = a⁻¹ * pconj a b := by
  simp only [pcomm, pconj]; group

theorem pcomm_mul_pconj_telescope (c g h : G) :
    pcomm c (g * h) = pcomm c g * pcomm (pconj c g) h := by
  simp only [pcomm, pconj]; group

theorem pcomm_pconj (a b g : G) : pcomm (pconj a g) (pconj b g) = pconj (pcomm a b) g := by
  simp only [pcomm, pconj]; group

section Normal

variable (N : Subgroup G) [N.Normal]

theorem pcomm_mem_commutator {a b : G} (ha : a ∈ N) (hb : b ∈ N) : pcomm a b ∈ ⁅N, N⁆ := by
  have h := Subgroup.commutator_mem_commutator (N.inv_mem ha) (N.inv_mem hb)
  simpa [commutatorElement_def, pcomm] using h

theorem pcomm_mem_normal {a : G} (ha : a ∈ N) (g : G) : pcomm a g ∈ N := by
  have : pcomm a g = a⁻¹ * (g⁻¹ * a * g) := by simp only [pcomm]; group
  rw [this]
  exact N.mul_mem (N.inv_mem ha) (Subgroup.Normal.conj_mem' inferInstance a ha g)

theorem pconj_mem_normal {a : G} (ha : a ∈ N) (g : G) : pconj a g ∈ N := by
  exact Subgroup.Normal.conj_mem' inferInstance a ha g

end Normal

end NikolovSegal.KeyThm.Prop71
