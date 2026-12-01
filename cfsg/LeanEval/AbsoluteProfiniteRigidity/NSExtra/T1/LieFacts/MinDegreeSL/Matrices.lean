module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Matrix facts for `SL_{m+1}(F)`: unipotent radical, Levi factor, transvections

The abelian subgroup `X = {[[1,0],[c,I]]}` (`xSL c`, `c : F^m`), the Levi factor `lvSL A`
(`A ∈ SL_m(F)`), their commutation relation, transitivity of `SL_m(F)` on nonzero vectors
(`m ≥ 2`) and the fact that a normal subgroup containing `X` is everything.

## Main definitions and results

* `xMat`, `xSL`, `xHom`: the unipotent radical `X`; `lvMat`, `lvSL`, `lvHom`: the Levi factor.
* `lvSL_mul_xSL`: `A · x(c) = x(A c) · A`.
* `exists_SL_mulVec_eq`: `SL_m(F)` is transitive on nonzero vectors for `m ≥ 2`.
* `steinberg_commutator`, `diag2n_eq_transvection_prod`: transvection relations used to show that
  transvections generate.

## Blueprint

Matrix input for the minimal-degree argument of `LieFacts/MinDegreeSL.lean`, i.e. node `LS-A`
(`lieQuasirandomWeak_typeA`) of `BLUEPRINT.md`.

## References

Landazuri–Seitz, J. Algebra 32 (1974); Nikolov–Segal, arXiv 1102.3037 (Invent. Math. 190 (2012)),
Prop. 1.22.  The relations are the classical Steinberg commutator relations.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open Matrix
open scoped commutatorElement

variable {K : Type*} [Field K] {m : ℕ}

/-- The vector `(0, c)` in `F^(m+1)`: the first coordinate is `0`, the rest is `c`. -/
def colV (c : Fin m → K) : Fin (m + 1) → K := Fin.cons 0 c

/-- The unipotent matrix `[[1, 0], [c, I]]` (identity plus `c` in the first column below the
diagonal). -/
def xMat (c : Fin m → K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  1 + Matrix.vecMulVec (colV c) (Pi.single 0 1)

/-- `xMat c` has determinant `1`. -/
theorem xMat_det (c : Fin m → K) : (xMat c).det = 1 := by
  rw [xMat, Matrix.vecMulVec_eq (Fin 1), Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [colV]

/-- `xMat` is additive: `xMat (c + d) = xMat c * xMat d`. -/
theorem xMat_add (c d : Fin m → K) : xMat (c + d) = xMat c * xMat d := by
  have h0 : (Pi.single (0 : Fin (m + 1)) (1 : K) : Fin (m + 1) → K) ⬝ᵥ colV d = 0 := by
    simp [colV, single_dotProduct]
  have : xMat c * xMat d = 1 + Matrix.vecMulVec (colV c) (Pi.single 0 1) +
      Matrix.vecMulVec (colV d) (Pi.single 0 1) := by
    simp only [xMat, add_mul, mul_add, one_mul, mul_one, Matrix.vecMulVec_mul_vecMulVec, h0,
      zero_smul, Matrix.vecMulVec_zero]
    abel
  rw [this, xMat]
  have : colV (c + d) = colV c + colV d := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [colV]
  rw [this, Matrix.add_vecMulVec]
  abel

/-- `xMat 0` is the identity matrix. -/
theorem xMat_zero : xMat (0 : Fin m → K) = 1 := by
  have : colV (0 : Fin m → K) = 0 := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [colV]
  simp [xMat, this]

/-- The Levi block matrix `diag(1, A)` embedding `A : Matrix (Fin m) (Fin m) K`. -/
def lvMat (A : Matrix (Fin m) (Fin m) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => A i' j') j) i

/-- `det (lvMat A) = det A`. -/
theorem lvMat_det (A : Matrix (Fin m) (Fin m) K) : (lvMat A).det = A.det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · simp only [lvMat, Matrix.of_apply, Fin.cases_zero, Fin.val_zero, pow_zero, one_mul]
    rw [Fin.succAbove_zero]
    congr 1
  · intro j _ hj
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
    simp [lvMat]
  · simp

/-- `lvMat` is multiplicative. -/
theorem lvMat_mul (A B : Matrix (Fin m) (Fin m) K) : lvMat (A * B) = lvMat A * lvMat B := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [lvMat, Matrix.mul_apply, Fin.sum_univ_succ]

/-- `lvMat 1` is the identity matrix. -/
theorem lvMat_one : lvMat (1 : Matrix (Fin m) (Fin m) K) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [lvMat, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- Commutation relation `lvMat A * xMat c = xMat (A *ᵥ c) * lvMat A`. -/
theorem lvMat_mul_xMat (A : Matrix (Fin m) (Fin m) K) (c : Fin m → K) :
    lvMat A * xMat c = xMat (A *ᵥ c) * lvMat A := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [lvMat, xMat, colV, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMulVec_apply,
      Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, Fin.succ_ne_zero,
      (Fin.succ_ne_zero _).symm]

/-- `xMat c` as an element of `SL_{m+1}(K)`. -/
def xSL (c : Fin m → K) : Matrix.SpecialLinearGroup (Fin (m + 1)) K :=
  ⟨xMat c, xMat_det c⟩

/-- The underlying matrix of `xSL c` is `xMat c`. -/
theorem coe_xSL (c : Fin m → K) : ((xSL c : Matrix.SpecialLinearGroup (Fin (m + 1)) K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K) = xMat c := rfl

/-- The embedding of the abelian group `K^m` as the unipotent radical `X ≤ SL_{m+1}(K)`. -/
def xHom : Multiplicative (Fin m → K) →* Matrix.SpecialLinearGroup (Fin (m + 1)) K where
  toFun c := xSL c.toAdd
  map_one' := Subtype.ext (by rw [coe_xSL, toAdd_one, xMat_zero]; rfl)
  map_mul' a b := Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_mul, coe_xSL, coe_xSL, coe_xSL, toAdd_mul, xMat_add])

/-- The Levi element `diag(1, A)` of `SL_{m+1}(K)` attached to `A ∈ SL_m(K)`. -/
def lvSL (A : Matrix.SpecialLinearGroup (Fin m) K) :
    Matrix.SpecialLinearGroup (Fin (m + 1)) K :=
  ⟨lvMat A, by rw [lvMat_det, A.2]⟩

/-- The underlying matrix of `lvSL A` is `lvMat A`. -/
theorem coe_lvSL (A : Matrix.SpecialLinearGroup (Fin m) K) :
    ((lvSL A : Matrix.SpecialLinearGroup (Fin (m + 1)) K) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) = lvMat A := rfl

/-- The Levi embedding `SL_m(K) →* SL_{m+1}(K)`, `A ↦ diag(1, A)`. -/
def lvHom :
    Matrix.SpecialLinearGroup (Fin m) K →* Matrix.SpecialLinearGroup (Fin (m + 1)) K where
  toFun := lvSL
  map_one' := Subtype.ext (by rw [coe_lvSL, Matrix.SpecialLinearGroup.coe_one, lvMat_one]; rfl)
  map_mul' A B := Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_mul, coe_lvSL, coe_lvSL, coe_lvSL,
      Matrix.SpecialLinearGroup.coe_mul, lvMat_mul])

/-- The Levi factor acts on the unipotent radical by `A · x(c) = x(A c) · A`. -/
theorem lvSL_mul_xSL (A : Matrix.SpecialLinearGroup (Fin m) K) (c : Fin m → K) :
    lvHom A * xSL c = xSL ((A : Matrix (Fin m) (Fin m) K) *ᵥ c) * lvHom A :=
  Subtype.ext (lvMat_mul_xMat _ _)


/-- For `m ≥ 2` and `c ≠ 0` there is `d ∈ SL_m(K)` sending the first basis vector to `c` times it. -/
theorem diagSL_exists {m : ℕ} (hm : 2 ≤ m) (c : K) (hc : c ≠ 0) :
    ∃ d : Matrix.SpecialLinearGroup (Fin m) K,
      (d : Matrix (Fin m) (Fin m) K) *ᵥ (Pi.single ⟨0, by omega⟩ 1) = Pi.single ⟨0, by omega⟩ c := by
  classical
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let f : Fin m → K := fun i => if i = i0 then c else if i = i1 then c⁻¹ else 1
  refine ⟨⟨Matrix.diagonal f, ?_⟩, ?_⟩
  · rw [Matrix.det_diagonal, Fintype.prod_eq_mul i0 i1 h01 (fun x hx => by
      simp [f, hx.1, hx.2])]
    simp [f, h01, h01.symm, hc]
  · ext j
    simp only [Matrix.mulVec_diagonal, f, Pi.single_apply]
    by_cases hj : j = i0 <;> simp [hj, i0]

/-- For `m ≥ 2`, every nonzero vector is moved by some element of `SL_m(K)` to a nonzero multiple of
the first basis vector. -/
theorem exists_SL_mulVec_eq_single {m : ℕ} (hm : 2 ≤ m)
    {x : Fin m → K} (hx : x ≠ 0) :
    ∃ (g : Matrix.SpecialLinearGroup (Fin m) K) (a : K), a ≠ 0 ∧
      (g : Matrix (Fin m) (Fin m) K) *ᵥ x = Pi.single ⟨0, by omega⟩ a := by
  classical
  have he : (Pi.single (⟨0, by omega⟩ : Fin m) (1 : K) : Fin m → K) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Matrix.SpecialLinearGroup (Fin m) K)
    (Projectivization.mk K x hx) (Projectivization.mk K _ he)
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at hg
  obtain ⟨c, hc⟩ := hg
  have hc' : (g : Matrix (Fin m) (Fin m) K) *ᵥ x = (c : K) • Pi.single (⟨0, by omega⟩ : Fin m) (1 : K) := by
    have : (g : Matrix (Fin m) (Fin m) K) *ᵥ x = c • Pi.single (⟨0, by omega⟩ : Fin m) (1 : K) := hc.symm
    rw [this, Units.smul_def]
  refine ⟨g, (c : K), c.ne_zero, ?_⟩
  rw [hc']
  ext j
  by_cases hj : j = ⟨0, by omega⟩ <;> simp [Pi.single_apply, hj]

/-- For `m ≥ 2`, `SL_m(K)` acts transitively on the nonzero vectors of `K^m`. -/
theorem exists_SL_mulVec_eq {m : ℕ} (hm : 2 ≤ m)
    {x y : Fin m → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : Matrix.SpecialLinearGroup (Fin m) K, (g : Matrix (Fin m) (Fin m) K) *ᵥ x = y := by
  obtain ⟨g₁, a, ha, h₁⟩ := exists_SL_mulVec_eq_single hm hx
  obtain ⟨g₂, b, hb, h₂⟩ := exists_SL_mulVec_eq_single hm hy
  obtain ⟨d, hd⟩ := diagSL_exists hm (b / a) (div_ne_zero hb ha)
  refine ⟨g₂⁻¹ * d * g₁, ?_⟩
  have hd' : (d : Matrix (Fin m) (Fin m) K) *ᵥ (Pi.single ⟨0, by omega⟩ a) =
      Pi.single ⟨0, by omega⟩ b := by
    have : (Pi.single (⟨0, by omega⟩ : Fin m) a : Fin m → K) = a • Pi.single ⟨0, by omega⟩ 1 := by
      ext j; by_cases hj : j = ⟨0, by omega⟩ <;> simp [Pi.single_apply, hj]
    rw [this, Matrix.mulVec_smul, hd]
    ext j
    by_cases hj : j = ⟨0, by omega⟩ <;> simp [Pi.single_apply, hj, ha]
    · field_simp
  have hy' : (g₂ : Matrix (Fin m) (Fin m) K) *ᵥ y = Pi.single ⟨0, by omega⟩ b := h₂
  have e : ((g₂⁻¹ * d * g₁ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ x =
      ((g₂⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ
        ((d : Matrix (Fin m) (Fin m) K) *ᵥ ((g₁ : Matrix (Fin m) (Fin m) K) *ᵥ x)) := by
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [e, h₁, hd', ← hy', Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]


section Generation

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Steinberg commutator relation `[t_{ij}(a), t_{jk}(b)] = t_{ik}(ab)`. -/
theorem steinberg_commutator {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : K) :
    ⁅SpecialLinearGroup.transvection hij a, SpecialLinearGroup.transvection hjk b⁆ =
      SpecialLinearGroup.transvection hik (a * b) := by
  rw [commutatorElement_def, SpecialLinearGroup.transvection_inv,
    SpecialLinearGroup.transvection_inv]
  refine Subtype.ext ?_
  simp [SpecialLinearGroup.transvection_coe, mul_add, add_mul, hij, hjk, hik, hij.symm, hjk.symm,
    hik.symm, ← single_neg]
  abel

/-- The rank-two diagonal element `diag2n hij c hc` is a product of four transvections. -/
theorem diag2n_eq_transvection_prod {i j : ι} (hij : i ≠ j) {c : K} (hc : c ≠ 0) :
    SpecialLinearGroup.diag2n hij c hc =
      SpecialLinearGroup.transvection hij (1 : K) *
        SpecialLinearGroup.transvection hij.symm (c - 1) *
        SpecialLinearGroup.transvection hij (-c⁻¹) *
        SpecialLinearGroup.transvection hij.symm (c - c ^ 2) := by
  refine Subtype.ext ?_
  simp [SpecialLinearGroup.diag2n_coe, SpecialLinearGroup.transvection_coe, mul_add, add_mul, hij,
    hij.symm]
  ext p q
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply]
  grind

/-- A subgroup of `SL_ι(K)` containing all transvections is the whole group. -/
theorem eq_top_of_forall_transvection_mem [Nontrivial ι] (H : Subgroup (SpecialLinearGroup ι K))
    (h : ∀ (i j : ι) (hij : i ≠ j) (c : K), SpecialLinearGroup.transvection hij c ∈ H) :
    H = ⊤ := by
  refine top_unique fun g _ => ?_
  refine SpecialLinearGroup.diagonal_transvection_induction' (fun g => g ∈ H) g ?_ h
    (fun _ _ => H.mul_mem)
  intro i j hij c hc
  rw [diag2n_eq_transvection_prod hij hc]
  exact H.mul_mem (H.mul_mem (H.mul_mem (h _ _ _ _) (h _ _ _ _)) (h _ _ _ _)) (h _ _ _ _)

/-- Conjugating a transvection by the Weyl element `t_{ij}(1) t_{ji}(-1) t_{ij}(1)`. -/
theorem weyl_conj {i j : ι} (hij : i ≠ j) (c : K) :
    (SpecialLinearGroup.transvection hij (1 : K) * SpecialLinearGroup.transvection hij.symm (-1 : K) * SpecialLinearGroup.transvection hij (1 : K)) *
      SpecialLinearGroup.transvection hij.symm c *
      (SpecialLinearGroup.transvection hij (1 : K) * SpecialLinearGroup.transvection hij.symm (-1 : K) * SpecialLinearGroup.transvection hij (1 : K))⁻¹ =
      SpecialLinearGroup.transvection hij (-c) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Subtype.ext ?_
  simp [SpecialLinearGroup.transvection_coe, mul_add, add_mul, hij, hij.symm]
  ext p q
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  grind

end Generation

/-- `xSL` of a coordinate vector is the transvection `t_{j+1, 0}`. -/
theorem xSL_pi_single (j : Fin m) (a : K) :
    xSL (Pi.single j a) = SpecialLinearGroup.transvection (Fin.succ_ne_zero j) a := by
  refine Subtype.ext ?_
  ext p q
  refine Fin.cases ?_ (fun p => ?_) p <;> refine Fin.cases ?_ (fun q => ?_) q <;>
    simp [coe_xSL, xMat, colV, Matrix.vecMulVec_apply, SpecialLinearGroup.transvection_coe,
      Matrix.single_apply, Matrix.one_apply, Pi.single_apply, Fin.succ_ne_zero,
      (Fin.succ_ne_zero _).symm, Fin.succ_inj, eq_comm (a := j)]

/-- A normal subgroup of `SL_{m+1}(K)`, `m ≥ 1`, containing all `xSL c` is the whole group. -/
theorem eq_top_of_normal_of_xSL_mem (hm : 1 ≤ m) (N : Subgroup (SpecialLinearGroup (Fin (m + 1)) K))
    [N.Normal] (h : ∀ c : Fin m → K, xSL c ∈ N) : N = ⊤ := by
  haveI : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  have h1 : ∀ (i : Fin (m + 1)) (hi : i ≠ 0) (c : K),
      SpecialLinearGroup.transvection hi c ∈ N := by
    intro i hi c
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    rw [← xSL_pi_single]
    exact h _
  have h2 : ∀ (k : Fin (m + 1)) (hk : 0 ≠ k) (c : K),
      SpecialLinearGroup.transvection hk c ∈ N := by
    intro k hk c
    have := Subgroup.Normal.conj_mem (n := SpecialLinearGroup.transvection hk.symm (-c))
      inferInstance (h1 k hk.symm (-c))
      (SpecialLinearGroup.transvection hk (1 : K) * SpecialLinearGroup.transvection hk.symm (-1 : K) *
        SpecialLinearGroup.transvection hk (1 : K))
    rwa [weyl_conj hk, neg_neg] at this
  refine eq_top_of_forall_transvection_mem N fun i j hij c => ?_
  by_cases hi : i = 0
  · subst hi; exact h2 j hij c
  by_cases hj : j = 0
  · subst hj; exact h1 i hi c
  have := N.mul_mem (N.mul_mem (N.mul_mem (h1 i hi c) (h2 j (Ne.symm hj) 1))
    (N.inv_mem (h1 i hi c))) (N.inv_mem (h2 j (Ne.symm hj) 1))
  rwa [← commutatorElement_def, steinberg_commutator hi (Ne.symm hj) hij, mul_one] at this

end NikolovSegal.KeyThm.T1
