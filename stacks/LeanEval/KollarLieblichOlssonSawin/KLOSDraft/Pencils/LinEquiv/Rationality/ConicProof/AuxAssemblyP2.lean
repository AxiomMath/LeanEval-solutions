module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.DescentLemmas

set_option maxSynthPendingDepth 3

/-!
# Conic proof assembly: the space `R' · P₂` and quadratic relations among a basis
-/

@[expose] public noncomputable section

namespace KLOS.Conic.Assembly

variable {k' : Type*} [Field k']

lemma mem_P2 {q : RatFunc k'} (hq : q ∈ P2 k') :
    ∃ a b c : k', q = a • (1 : RatFunc k') + b • RatFunc.X + c • RatFunc.X ^ 2 := by
  unfold P2 at hq
  rw [Submodule.mem_span_insert] at hq
  obtain ⟨a, z, hz, rfl⟩ := hq
  rw [Submodule.mem_span_insert] at hz
  obtain ⟨b, z', hz', rfl⟩ := hz
  rw [Submodule.mem_span_singleton] at hz'
  obtain ⟨c, rfl⟩ := hz'
  exact ⟨a, b, c, by rw [add_assoc]⟩

lemma exists_coeffs (R' : RatFunc k') {x : RatFunc k'} (hx : x ∈ (P2 k').map (LinearMap.mulLeft k' R')) :
    ∃ m : Fin 3 → k', x = R' * ∑ l : Fin 3, m l • (RatFunc.X : RatFunc k') ^ (l : ℕ) := by
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨a, b, c, rfl⟩ := mem_P2 hq
  refine ⟨![a, b, c], ?_⟩
  simp [Fin.sum_univ_three]

/-- Six products of three elements of `R' · P₂` are `k'`-linearly dependent: they lie in
`R'² · span{1,X,X²,X³,X⁴}`, of dimension `≤ 5`. -/
lemma products_not_linearIndependent (R' : RatFunc k') (w : Fin 3 → RatFunc k')
    (hw : ∀ i, w i ∈ (P2 k').map (LinearMap.mulLeft k' R')) :
    ¬ LinearIndependent k'
      ![w 0 * w 0, w 0 * w 1, w 0 * w 2, w 1 * w 1, w 1 * w 2, w 2 * w 2] := by
  intro hli
  set T : Submodule k' (RatFunc k') :=
    Submodule.span k' (Set.range fun l : Fin 5 => R' ^ 2 * (RatFunc.X : RatFunc k') ^ (l : ℕ)) with hT
  have hprod : ∀ i j, w i * w j ∈ T := by
    intro i j
    obtain ⟨m, hm⟩ := exists_coeffs R' (hw i)
    obtain ⟨n, hn⟩ := exists_coeffs R' (hw j)
    have : w i * w j = ∑ l : Fin 3, ∑ l' : Fin 3, (m l * n l') •
        (R' ^ 2 * (RatFunc.X : RatFunc k') ^ ((l : ℕ) + l')) := by
      rw [hm, hn]
      simp only [Fin.sum_univ_three, Algebra.smul_def, map_add, map_mul, pow_add, map_mul]
      ring
    rw [this]
    refine Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun l' _ => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨⟨(l : ℕ) + l', ?_⟩, rfl⟩
    omega
  have hmem : ∀ t, ![w 0 * w 0, w 0 * w 1, w 0 * w 2, w 1 * w 1, w 1 * w 2, w 2 * w 2] t ∈ T := by
    intro t
    fin_cases t <;> exact hprod _ _
  let v' : Fin 6 → T := fun t => ⟨_, hmem t⟩
  have hli' : LinearIndependent k' v' := by
    apply LinearIndependent.of_comp T.subtype
    exact hli
  haveI : Module.Finite k' T := FiniteDimensional.span_of_finite k' (Set.finite_range _)
  have h1 := hli'.fintype_card_le_finrank
  have h2 : Module.finrank k' T ≤ 5 := by
    have := finrank_range_le_card (R := k') (fun l : Fin 5 => R' ^ 2 * (RatFunc.X : RatFunc k') ^ (l : ℕ))
    simpa [Set.finrank, hT] using this
  simp at h1
  omega

/-- Any nonzero symmetric quadratic relation among a `k'`-basis `w` of `R' · P₂` is nondegenerate.
Proof: `wᵢ = R' qᵢ`, `qᵢ = Σₗ Mᵢₗ Xˡ` with `M` invertible; cancel `R'²`; then `C' = MᵀCM`
satisfies `Σ C'ₗₘ X^{l+m} = 0` as a polynomial, forcing `C' = s·[[0,0,-1],[0,2,0],[-1,0,0]]`
(char 0), `det C' = 2 s³`; `s = 0` would give `C = 0`. -/
lemma det_ne_zero_of_relation [CharZero k'] (R' : RatFunc k') (hR' : R' ≠ 0) (w : Fin 3 → RatFunc k')
    (hli : LinearIndependent k' w)
    (hspan : Submodule.span k' (Set.range w) = (P2 k').map (LinearMap.mulLeft k' R'))
    (C : Matrix (Fin 3) (Fin 3) k') (hC : C.IsSymm) (hC0 : C ≠ 0)
    (hrel : ∑ i, ∑ j, C i j • (w i * w j) = 0) : C.det ≠ 0 := by
  have hw' : ∀ i, w i ∈ (P2 k').map (LinearMap.mulLeft k' R') := fun i =>
    hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  choose M hM using fun i => exists_coeffs R' (hw' i)
  let Mm : Matrix (Fin 3) (Fin 3) k' := Matrix.of M
  have hMdet : Mm.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hv
    have hl := Fintype.linearIndependent_iff.mp hli v ?_
    · funext i; exact hl i
    have e : ∀ l, ∑ i, v i * M i l = 0 := fun l => by
      have := congrFun hv0 l
      simpa [Matrix.vecMul, dotProduct, Mm] using this
    have : ∑ i, v i • w i = R' * ∑ l : Fin 3, (∑ i, v i * M i l) • (RatFunc.X : RatFunc k') ^ (l : ℕ) := by
      simp only [hM, Fin.sum_univ_three, Algebra.smul_def, map_add, map_mul, smul_eq_mul]
      ring
    rw [this]
    simp [e]
  set D : Matrix (Fin 3) (Fin 3) k' := Mm.transpose * C * Mm with hD
  have hDsymm : D.IsSymm := by
    simp [Matrix.IsSymm, hD, Matrix.transpose_mul, hC.eq, mul_assoc]
  have hDe : ∀ l m, D l m = ∑ i, ∑ j, C i j * M i l * M j m := by
    intro l m
    simp [hD, Mm, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
    ring
  have hid : ∑ i, ∑ j, C i j • (w i * w j) =
      R' ^ 2 * ∑ l : Fin 3, ∑ m : Fin 3, D l m • (RatFunc.X : RatFunc k') ^ ((l : ℕ) + m) := by
    simp only [hDe, hM, Fin.sum_univ_three, Algebra.smul_def, map_add, map_mul, pow_add, map_sum]
    ring
  rw [hid] at hrel
  have hR2 : R' ^ 2 ≠ 0 := pow_ne_zero 2 hR'
  have hsum := (mul_eq_zero.mp hrel).resolve_left hR2
  have hpoly : (∑ l : Fin 3, ∑ m : Fin 3, Polynomial.C (D l m) * Polynomial.X ^ ((l : ℕ) + m) : Polynomial k') = 0 := by
    apply RatFunc.algebraMap_injective k'
    rw [map_zero, ← hsum]
    simp [Algebra.smul_def, RatFunc.algebraMap_X]
  have hc : ∀ n, ∑ l : Fin 3, ∑ m : Fin 3, (if n = (l : ℕ) + m then D l m else 0) = 0 := by
    intro n
    have := congrArg (fun p => Polynomial.coeff p n) hpoly
    simpa [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using this
  have e00 : D 0 0 = 0 := by have := hc 0; simp [Fin.sum_univ_three] at this; exact this
  have e01 : D 0 1 + D 1 0 = 0 := by have := hc 1; simp [Fin.sum_univ_three] at this; exact this
  have e02 : D 0 2 + D 1 1 + D 2 0 = 0 := by have := hc 2; simp [Fin.sum_univ_three] at this; exact this
  have e12 : D 1 2 + D 2 1 = 0 := by have := hc 3; simp [Fin.sum_univ_three] at this; exact this
  have e22 : D 2 2 = 0 := by have := hc 4; simp [Fin.sum_univ_three] at this; exact this
  have s01 := hDsymm.apply 0 1
  have s02 := hDsymm.apply 0 2
  have s12 := hDsymm.apply 1 2
  have two : (2 : k') ≠ 0 := two_ne_zero
  have z01 : D 0 1 = 0 := by
    have : (2 : k') * D 0 1 = 0 := by linear_combination e01 - s01
    exact (mul_eq_zero.mp this).resolve_left two
  have z12 : D 1 2 = 0 := by
    have : (2 : k') * D 1 2 = 0 := by linear_combination e12 - s12
    exact (mul_eq_zero.mp this).resolve_left two
  have h11 : D 1 1 = -2 * D 0 2 := by linear_combination e02 - s02
  have h20 : D 2 0 = D 0 2 := s02
  have h10 : D 1 0 = 0 := by linear_combination s01 + z01
  have h21 : D 2 1 = 0 := by linear_combination s12 + z12
  have hdetD : D.det = Mm.det * C.det * Mm.det := by
    simp [hD, Matrix.det_mul, Matrix.det_transpose]
  intro hdetC
  have hD0 : D.det = 0 := by rw [hdetD, hdetC]; ring
  rw [Matrix.det_fin_three] at hD0
  have hs : D 0 2 = 0 := by
    have h3 : (D 0 2) ^ 3 = 0 := by
      rw [e00, e22, z01, z12, h20, h10, h21, h11] at hD0
      linear_combination (1 / 2 : k') * hD0
    exact pow_eq_zero_iff (by norm_num) |>.mp h3
  have hDz : D = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · exact e00
    · exact z01
    · exact hs
    · exact h10
    · rw [h11, hs]; ring
    · exact z12
    · rw [h20, hs]
    · exact h21
    · exact e22
  have hu : IsUnit Mm := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hMdet)
  have hut : IsUnit Mm.transpose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hMdet
  apply hC0
  have h1 : Mm.transpose * (C * Mm) = 0 := by rw [← mul_assoc]; exact hDz
  have h2 := (hut.mul_right_eq_zero).mp h1
  exact (hu.mul_left_eq_zero).mp h2
