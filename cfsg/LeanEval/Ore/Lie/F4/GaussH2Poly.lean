module

public import LeanEval.Ore.Lie.F4.GaussH2Defs
public import CFSG.Blueprint.ChevalleyParameterAddition

/-!
# H2′ W3: polynomial expansion of `y_j(-w) Q y_j(w)` with first-order coefficients.

Strengthening of `y_conj_poly` (GaussPoly.lean): `Q` an arbitrary matrix, and the constant and
linear coefficients of the entry polynomial are identified.  Use
`Ay`, `natMat_yUnit`, `(Ay τ j a b).coeff 0 = δ_{ab}`, `coeff 1 = Fmat`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

variable {τ : Tag} {K : Type} [Field K]


private theorem coeff_one_mul (f g : K[X]) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ]

private theorem coeff_zero_mul' (f g : K[X]) : (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  simp [coeff_mul]

private theorem comp_negX_coeff (f : K[X]) (n : ℕ) :
    (f.comp (-X)).coeff n = (-1) ^ n * f.coeff n := by
  have : (-X : K[X]) = C (-1) * X := by simp
  rw [this, comp_C_mul_X_coeff, mul_comm]

private theorem sumcoef (F : Fin (nLab τ) → Fin (nLab τ) → K[X]) (n : ℕ) :
    (∑ b, ∑ a, F a b).coeff n = ∑ b, ∑ a, (F a b).coeff n := by
  simp [finset_sum_coeff]

section
variable (P : Fin (nLab τ) → Fin (nLab τ) → K[X]) (F : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K)
  (h0 : ∀ a b, (P a b).coeff 0 = if a = b then 1 else 0) (h1 : ∀ a b, (P a b).coeff 1 = F a b)
  (Q : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K) (r c : Fin (nLab τ))
include h0 h1

private theorem conjY_coeffs :
    (∑ b, ∑ a, (P r a).comp (-X) * C (Q a b) * P b c).coeff 0 = Q r c ∧
    (∑ b, ∑ a, (P r a).comp (-X) * C (Q a b) * P b c).coeff 1 = (Q * F - F * Q) r c := by
  constructor
  · rw [sumcoef]
    simp [coeff_zero_mul', comp_negX_coeff, h0, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · rw [sumcoef]
    simp only [coeff_one_mul, coeff_zero_mul', comp_negX_coeff, coeff_C_zero, coeff_C, h0, h1,
      Matrix.sub_apply, Matrix.mul_apply]
    simp [Finset.sum_add_distrib, mul_add, add_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.sum_sub_distrib, mul_comm, sub_eq_add_neg, add_comm]

private theorem conjX_coeffs :
    (∑ b, ∑ a, P r a * C (Q a b) * (P b c).comp (-X)).coeff 0 = Q r c ∧
    (∑ b, ∑ a, P r a * C (Q a b) * (P b c).comp (-X)).coeff 1 = (F * Q - Q * F) r c := by
  constructor
  · rw [sumcoef]
    simp [coeff_zero_mul', comp_negX_coeff, h0, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · rw [sumcoef]
    simp only [coeff_one_mul, coeff_zero_mul', comp_negX_coeff, coeff_C_zero, coeff_C, h0, h1,
      Matrix.sub_apply, Matrix.mul_apply]
    simp [Finset.sum_add_distrib, mul_add, add_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.sum_sub_distrib, mul_comm, sub_eq_add_neg, add_comm]
end

theorem Ay_coeff_zero (j : Fin τ.rank) (a b : Fin (nLab τ)) :
    (((Ay τ j a b).coeff 0 : ℤ) : K) = if a = b then 1 else 0 := by
  have h := natMat_yUnit (K := K) j 0 a b
  have e : natMat τ K (yUnit τ K j 0 : Module.End K (RootModule τ K)) = 1 := by
    have : (yUnit τ K j 0 : Module.End K (RootModule τ K)) = 1 := yOp_zero j
    rw [this, map_one]
  rw [e] at h
  rw [eval₂_at_zero, Matrix.one_apply] at h
  simpa using h.symm

theorem natMat_xUnit {K : Type} [Field K] (j : Fin τ.rank) (w : K) (a b : Fin (nLab τ)) :
    natMat τ K (xUnit τ K j w : Module.End K (RootModule τ K)) a b =
      (AxP τ j a b).eval₂ (Int.castRingHom K) w := by
  have h := CFSG.LieType.Steinberg.Adjoint.BaseChange.xOp (τ := τ) (f := Polynomial.eval₂RingHom (Int.castRingHom K) w) j X
  have h2 := natMat_of_baseChange h
  have : (Polynomial.eval₂RingHom (Int.castRingHom K) w) X = w := by simp
  rw [this] at h2
  change natMat τ K (xOp τ K j w) a b = _
  rw [h2]
  simp [AxP, RingHom.mapMatrix_apply, Matrix.map_apply]

theorem Ax_coeff_zero (j : Fin τ.rank) (a b : Fin (nLab τ)) :
    (((AxP τ j a b).coeff 0 : ℤ) : K) = if a = b then 1 else 0 := by
  have h := natMat_xUnit (K := K) j 0 a b
  have e : natMat τ K (xUnit τ K j 0 : Module.End K (RootModule τ K)) = 1 := by
    have : (xUnit τ K j 0 : Module.End K (RootModule τ K)) = 1 := xOp_zero j
    rw [this, map_one]
  rw [e] at h
  rw [eval₂_at_zero, Matrix.one_apply] at h
  simpa using h.symm

theorem y_conj_matrix_poly (j : Fin τ.rank) (Q : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K)
    (r c : Fin (nLab τ)) :
    ∃ R : K[X], R.natDegree ≤ 2 * polySup τ ∧
      (∀ w : K, (Ymat j (-w) * Q * Ymat j w) r c = R.eval w) ∧
      R.coeff 0 = Q r c ∧ R.coeff 1 = (Q * Fmat τ K j - Fmat τ K j * Q) r c := by
  classical
  set PA : Fin (nLab τ) → Fin (nLab τ) → K[X] := fun a b => (Ay τ j a b).map (Int.castRingHom K)
    with hPA
  have hdeg : ∀ a b, (PA a b).natDegree ≤ polySup τ := fun a b =>
    (natDegree_map_le).trans (natDegree_Ay_le j a b)
  have hev : ∀ a b (w : K), (PA a b).eval w = Ymat j w a b := by
    intro a b w
    rw [hPA, eval_map, ← natMat_yUnit]
    simp only [Ymat]
  have hc := conjY_coeffs PA (Fmat τ K j) (fun a b => by
      simp only [hPA, coeff_map]; exact Ay_coeff_zero j a b) (fun a b => by
      simp only [hPA, coeff_map, Fmat, Emat, Ax]; rfl) Q r c
  refine ⟨∑ b, ∑ a, (PA r a).comp (-X) * C (Q a b) * PA b c, ?_, fun w => ?_, hc.1, hc.2⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun b _ => natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    refine (natDegree_mul_le).trans ?_
    have h1 : ((PA r a).comp (-X) * C (Q a b)).natDegree ≤ polySup τ := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, add_zero, natDegree_comp]
      simpa using hdeg r a
    have h2 := hdeg b c
    omega
  · simp only [Matrix.mul_apply, eval_finset_sum, eval_mul, eval_comp,
      eval_neg, eval_X, eval_C, hev]
    simp only [Finset.sum_mul]

theorem x_conj_matrix_poly (j : Fin τ.rank) (Q : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K)
    (r c : Fin (nLab τ)) :
    ∃ R : K[X], R.natDegree ≤ 2 * polySupX τ ∧
      (∀ w : K, (Xmat j w * Q * Xmat j (-w)) r c = R.eval w) ∧
      R.coeff 0 = Q r c ∧ R.coeff 1 = (Emat τ K j * Q - Q * Emat τ K j) r c := by
  classical
  set PA : Fin (nLab τ) → Fin (nLab τ) → K[X] := fun a b => (AxP τ j a b).map (Int.castRingHom K)
    with hPA
  have hdeg : ∀ a b, (PA a b).natDegree ≤ polySupX τ := fun a b =>
    (natDegree_map_le).trans (natDegree_AxP_le j a b)
  have hev : ∀ a b (w : K), (PA a b).eval w = Xmat j w a b := by
    intro a b w
    rw [hPA, eval_map, ← natMat_xUnit]
    simp only [Xmat]
  have hc := conjX_coeffs PA (Emat τ K j) (fun a b => by
      simp only [hPA, coeff_map]; exact Ax_coeff_zero j a b) (fun a b => by
      simp only [hPA, coeff_map, Fmat, Emat, Ax]; rfl) Q r c
  refine ⟨∑ b, ∑ a, PA r a * C (Q a b) * (PA b c).comp (-X), ?_, fun w => ?_, hc.1, hc.2⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun b _ => natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    refine (natDegree_mul_le).trans ?_
    have h1 : (PA r a * C (Q a b)).natDegree ≤ polySupX τ := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, add_zero]
      exact hdeg r a
    have h2 : ((PA b c).comp (-X)).natDegree ≤ polySupX τ := by
      rw [natDegree_comp]; simpa using hdeg b c
    omega
  · simp only [Matrix.mul_apply, eval_finset_sum, eval_mul, eval_comp,
      eval_neg, eval_X, eval_C, hev]
    simp only [Finset.sum_mul]

theorem y_conj_matrix_poly_D (j : Fin τ.rank) (Q : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K)
    (r c : Fin (nLab τ)) (D : ℕ)
    (hD : ∀ a b, Ay τ j r a ≠ 0 → Ay τ j b c ≠ 0 →
      (Ay τ j r a).natDegree + (Ay τ j b c).natDegree ≤ D) :
    ∃ R : K[X], R.natDegree ≤ D ∧
      (∀ w : K, (Ymat j (-w) * Q * Ymat j w) r c = R.eval w) ∧
      R.coeff 0 = Q r c ∧ R.coeff 1 = (Q * Fmat τ K j - Fmat τ K j * Q) r c := by
  classical
  set PA : Fin (nLab τ) → Fin (nLab τ) → K[X] := fun a b => (Ay τ j a b).map (Int.castRingHom K)
    with hPA
  have hev : ∀ a b (w : K), (PA a b).eval w = Ymat j w a b := by
    intro a b w
    rw [hPA, eval_map, ← natMat_yUnit]
    simp only [Ymat]
  have hc := conjY_coeffs PA (Fmat τ K j) (fun a b => by
      simp only [hPA, coeff_map]; exact Ay_coeff_zero j a b) (fun a b => by
      simp only [hPA, coeff_map, Fmat, Emat, Ax]; rfl) Q r c
  refine ⟨∑ b, ∑ a, (PA r a).comp (-X) * C (Q a b) * PA b c, ?_, fun w => ?_, hc.1, hc.2⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun b _ => natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    by_cases h1 : Ay τ j r a = 0
    · have : PA r a = 0 := by simp [hPA, h1]
      simp [this]
    by_cases h2 : Ay τ j b c = 0
    · have : PA b c = 0 := by simp [hPA, h2]
      simp [this]
    refine (natDegree_mul_le).trans ?_
    have e1 : ((PA r a).comp (-X) * C (Q a b)).natDegree ≤ (Ay τ j r a).natDegree := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, add_zero, natDegree_comp]
      simpa using (natDegree_map_le (f := Int.castRingHom K) (p := Ay τ j r a))
    have e2 : (PA b c).natDegree ≤ (Ay τ j b c).natDegree := natDegree_map_le
    have := hD a b h1 h2
    omega
  · simp only [Matrix.mul_apply, eval_finset_sum, eval_mul, eval_comp,
      eval_neg, eval_X, eval_C, hev]
    simp only [Finset.sum_mul]

theorem x_conj_matrix_poly_D (j : Fin τ.rank) (Q : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K)
    (r c : Fin (nLab τ)) (D : ℕ)
    (hD : ∀ a b, AxP τ j r a ≠ 0 → AxP τ j b c ≠ 0 →
      (AxP τ j r a).natDegree + (AxP τ j b c).natDegree ≤ D) :
    ∃ R : K[X], R.natDegree ≤ D ∧
      (∀ w : K, (Xmat j w * Q * Xmat j (-w)) r c = R.eval w) ∧
      R.coeff 0 = Q r c ∧ R.coeff 1 = (Emat τ K j * Q - Q * Emat τ K j) r c := by
  classical
  set PA : Fin (nLab τ) → Fin (nLab τ) → K[X] := fun a b => (AxP τ j a b).map (Int.castRingHom K)
    with hPA
  have hev : ∀ a b (w : K), (PA a b).eval w = Xmat j w a b := by
    intro a b w
    rw [hPA, eval_map, ← natMat_xUnit]
    simp only [Xmat]
  have hc := conjX_coeffs PA (Emat τ K j) (fun a b => by
      simp only [hPA, coeff_map]; exact Ax_coeff_zero j a b) (fun a b => by
      simp only [hPA, coeff_map, Fmat, Emat, Ax]; rfl) Q r c
  refine ⟨∑ b, ∑ a, PA r a * C (Q a b) * (PA b c).comp (-X), ?_, fun w => ?_, hc.1, hc.2⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun b _ => natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    by_cases h1 : AxP τ j r a = 0
    · have : PA r a = 0 := by simp [hPA, h1]
      simp [this]
    by_cases h2 : AxP τ j b c = 0
    · have : PA b c = 0 := by simp [hPA, h2]
      simp [this]
    refine (natDegree_mul_le).trans ?_
    have e1 : (PA r a * C (Q a b)).natDegree ≤ (AxP τ j r a).natDegree := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, add_zero]
      exact natDegree_map_le
    have e2 : ((PA b c).comp (-X)).natDegree ≤ (AxP τ j b c).natDegree := by
      rw [natDegree_comp]
      simpa using (natDegree_map_le (f := Int.castRingHom K) (p := AxP τ j b c))
    have := hD a b h1 h2
    omega
  · simp only [Matrix.mul_apply, eval_finset_sum, eval_mul, eval_comp,
      eval_neg, eval_X, eval_C, hev]
    simp only [Finset.sum_mul]

end CFSG.LeanEval.Ore.Chev
