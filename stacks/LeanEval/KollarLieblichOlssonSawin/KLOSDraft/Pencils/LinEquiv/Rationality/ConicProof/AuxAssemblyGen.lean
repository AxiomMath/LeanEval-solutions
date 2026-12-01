module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.DescentLemmas

set_option maxSynthPendingDepth 3

/-!
# Conic proof assembly: generation of `k'(X)` by the ratios of a basis of `R' · P₂`
-/

@[expose] public noncomputable section

namespace KLOS.Conic.Assembly

/-- If `z₀,z₁,z₂` is a `k'`-basis of `R' · P₂` then `k(z₀/z₂, z₁/z₂)(k') = k'(X)`:
`R' = Σ βᵢ zᵢ`, `R' X = Σ αᵢ zᵢ`, so `X = (α₀x+α₁y+α₂)/(β₀x+β₁y+β₂)`; and `k'(X) = ⊤`
is generated over `k'` by `X`. -/
lemma adjoin_eq_top_of_basis {k k' : Type*} [Field k] [Field k'] [Algebra k k'] (R' : RatFunc k')
    (hR' : R' ≠ 0) (z : Fin 3 → RatFunc k') (hli : LinearIndependent k' z)
    (hspan : Submodule.span k' (Set.range z) = (P2 k').map (LinearMap.mulLeft k' R')) :
    IntermediateField.adjoin (IntermediateField.adjoin k {z 0 / z 2, z 1 / z 2})
      (Set.range (RatFunc.C : k' → RatFunc k')) = ⊤ := by
  set M : IntermediateField k (RatFunc k') := IntermediateField.adjoin k {z 0 / z 2, z 1 / z 2}
    with hM
  set L := IntermediateField.adjoin M (Set.range (RatFunc.C : k' → RatFunc k')) with hL
  have hz2 : z 2 ≠ 0 := hli.ne_zero 2
  have hCL : ∀ c : k', (RatFunc.C c : RatFunc k') ∈ L := fun c =>
    IntermediateField.subset_adjoin M _ ⟨c, rfl⟩
  have hxL : z 0 / z 2 ∈ L := by
    have h : z 0 / z 2 ∈ M := IntermediateField.subset_adjoin k _ (by simp)
    exact IntermediateField.adjoin.algebraMap_mem M _ (⟨_, h⟩ : M)
  have hyL : z 1 / z 2 ∈ L := by
    have h : z 1 / z 2 ∈ M := IntermediateField.subset_adjoin k _ (by simp)
    exact IntermediateField.adjoin.algebraMap_mem M _ (⟨_, h⟩ : M)
  have hmem : ∀ w : RatFunc k', w ∈ (P2 k').map (LinearMap.mulLeft k' R') →
      ∃ c : Fin 3 → k', w = z 2 * ((RatFunc.C (c 0)) * (z 0 / z 2) + RatFunc.C (c 1) * (z 1 / z 2)
        + RatFunc.C (c 2)) := by
    intro w hw
    rw [← hspan] at hw
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k').1 hw
    refine ⟨c, ?_⟩
    rw [← hc]
    simp only [Fin.sum_univ_three, Algebra.smul_def]
    have : ∀ a : k', algebraMap k' (RatFunc k') a = RatFunc.C a := fun a => rfl
    simp only [this]
    field_simp
  have h1 : R' * 1 ∈ (P2 k').map (LinearMap.mulLeft k' R') :=
    ⟨1, Submodule.subset_span (by simp), by simp⟩
  have hX : R' * RatFunc.X ∈ (P2 k').map (LinearMap.mulLeft k' R') :=
    ⟨RatFunc.X, Submodule.subset_span (by simp), by simp⟩
  obtain ⟨b, hb⟩ := hmem _ h1
  obtain ⟨a, ha⟩ := hmem _ hX
  set A := RatFunc.C (a 0) * (z 0 / z 2) + RatFunc.C (a 1) * (z 1 / z 2) + RatFunc.C (a 2)
    with hA
  set B := RatFunc.C (b 0) * (z 0 / z 2) + RatFunc.C (b 1) * (z 1 / z 2) + RatFunc.C (b 2)
    with hB
  have hAL : A ∈ L := add_mem (add_mem (mul_mem (hCL _) hxL) (mul_mem (hCL _) hyL)) (hCL _)
  have hBL : B ∈ L := add_mem (add_mem (mul_mem (hCL _) hxL) (mul_mem (hCL _) hyL)) (hCL _)
  have hBne : B ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hb
    exact hR' (by simpa using hb)
  have hXeq : (RatFunc.X : RatFunc k') = A / B := by
    rw [eq_div_iff hBne]
    have e1 : R' * 1 = z 2 * B := hb
    have e2 : R' * RatFunc.X = z 2 * A := ha
    rw [mul_one] at e1
    apply mul_left_cancel₀ hR'
    calc R' * (RatFunc.X * B) = (R' * RatFunc.X) * B := by ring
      _ = z 2 * A * B := by rw [e2]
      _ = R' * A := by rw [e1]; ring
  have hXL : (RatFunc.X : RatFunc k') ∈ L := by rw [hXeq]; exact div_mem hAL hBL
  have hpoly : ∀ p : Polynomial k', algebraMap (Polynomial k') (RatFunc k') p ∈ L := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      exact mul_mem (hCL c) (pow_mem hXL n)
  rw [eq_top_iff]
  intro f _
  rw [← RatFunc.num_div_denom f]
  exact div_mem (hpoly _) (hpoly _)

end KLOS.Conic.Assembly

end
