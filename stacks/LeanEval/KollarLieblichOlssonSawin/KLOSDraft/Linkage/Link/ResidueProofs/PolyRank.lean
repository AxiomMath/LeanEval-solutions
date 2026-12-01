module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Claim 10.2.7 (linear algebra): a polynomial over `k` forcing full rank for two embeddings

Proof strategy.  For a pair `σ₁ ≠ σ₂` of embeddings `K → k̄`, the map
`(A_j) ↦ (∑ σ₁(b_j) A_j, ∑ σ₂(b_j) A_j)` is onto pairs of matrices over `k̄` (Dedekind independence
of `σ₁, σ₂`), so a fixed maximal minor `Q_{σ₁σ₂}` of the `2r × n` matrix is a nonzero polynomial over
`k̄`.  The product `Q` over all pairs is nonzero; a `k`-linear functional `ℓ : k̄ → k` applied to the
coefficients of `Q` gives a polynomial `P` over `k` with `P(A) ≠ 0 ⇒ Q(A) ≠ 0` for `A` rational.
-/

@[expose] public noncomputable section

open MvPolynomial Matrix

namespace KLOS

namespace Link

namespace Res

section LinAlg

variable {L : Type*} [Field L] {d : ℕ}

theorem exists_dual_pair (w₁ w₂ : Fin d → L)
    (h : ∀ c₁ c₂ : L, (∀ j, c₁ * w₁ j + c₂ * w₂ j = 0) → c₁ = 0 ∧ c₂ = 0) :
    ∃ u v : Fin d → L, w₁ ⬝ᵥ u = 1 ∧ w₂ ⬝ᵥ u = 0 ∧ w₁ ⬝ᵥ v = 0 ∧ w₂ ⬝ᵥ v = 1 := by
  let F : (Fin d → L) →ₗ[L] (Fin 2 → L) :=
    { toFun := fun u => ![w₁ ⬝ᵥ u, w₂ ⬝ᵥ u]
      map_add' := fun u u' => by
        ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun c u => by
        ext i; fin_cases i <;> simp [dotProduct_smul] }
  have hsurj : Function.Surjective F := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    apply hφ0
    have key : ∀ u : Fin d → L, φ ![1, 0] * (w₁ ⬝ᵥ u) + φ ![0, 1] * (w₂ ⬝ᵥ u) = 0 := by
      intro u
      have h1 : φ (F u) = 0 := hφ ⟨u, rfl⟩
      have h2 : F u = (w₁ ⬝ᵥ u) • ![1, 0] + (w₂ ⬝ᵥ u) • ![0, 1] := by
        ext i; fin_cases i <;> simp [F]
      rw [h2, map_add, map_smul, map_smul] at h1
      simpa [mul_comm] using h1
    have hc : φ ![1, 0] = 0 ∧ φ ![0, 1] = 0 := by
      apply h
      intro j
      have := key (Pi.single j 1)
      simpa [dotProduct_single, mul_comm] using this
    apply LinearMap.pi_ext'
    intro i
    apply LinearMap.ext_ring
    fin_cases i
    · have : (Pi.single 0 1 : Fin 2 → L) = ![1, 0] := by ext i; fin_cases i <;> simp
      simpa [this] using hc.1
    · have : (Pi.single 1 1 : Fin 2 → L) = ![0, 1] := by ext i; fin_cases i <;> simp
      simpa [this] using hc.2
  obtain ⟨u, hu⟩ := hsurj ![1, 0]
  obtain ⟨v, hv⟩ := hsurj ![0, 1]
  have e1 := congrFun hu 0
  have e2 := congrFun hu 1
  have e3 := congrFun hv 0
  have e4 := congrFun hv 1
  simp [F] at e1 e2 e3 e4
  exact ⟨u, v, e1, e2, e3, e4⟩

end LinAlg

section Descent

variable {k L ι : Type*} [Field k] [Field L] [Algebra k L] [Fintype ι]

/-- Descent from `L` to `k` of the nonvanishing at rational points of a nonzero polynomial. -/
theorem exists_descend (Q : MvPolynomial ι L) (hQ : Q ≠ 0) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧
      ∀ x : ι → k, eval x P ≠ 0 → eval (fun i => algebraMap k L (x i)) Q ≠ 0 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Q.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (MvPolynomial.ext _ _ (by simpa using h))
  obtain ⟨ℓ, hℓm⟩ : ∃ ℓ : L →ₗ[k] k, ℓ (Q.coeff m) ≠ 0 := by
    let bL := Module.Basis.ofVectorSpace k L
    have : bL.repr (Q.coeff m) ≠ 0 := by simpa using hm
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 this
    exact ⟨bL.coord i, by simpa [Module.Basis.coord_apply] using hi⟩
  refine ⟨∑ m' ∈ Q.support, monomial m' (ℓ (Q.coeff m')), ?_, ?_⟩
  · intro h0
    have h1 : (∑ m' ∈ Q.support, monomial m' (ℓ (Q.coeff m'))).coeff m = 0 := by rw [h0]; simp
    rw [coeff_sum] at h1
    simp only [coeff_monomial] at h1
    rw [Finset.sum_ite_eq'] at h1
    rw [if_pos (mem_support_iff.2 hm)] at h1
    exact hℓm h1
  · intro x hx h0
    apply hx
    have h1 : eval x (∑ m' ∈ Q.support, monomial m' (ℓ (Q.coeff m'))) =
        ℓ (eval (fun i => algebraMap k L (x i)) Q) := by
      rw [map_sum, eval_eq, map_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [eval_monomial, Finsupp.prod]
      have : (∏ i ∈ m'.support, (algebraMap k L (x i)) ^ m' i) =
          algebraMap k L (∏ i ∈ m'.support, x i ^ m' i) := by
        simp [map_prod]
      rw [this, mul_comm (Q.coeff m'), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [h1, h0, map_zero]

end Descent

section Main

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Module.Finite k K]
  {d : ℕ} (b : Module.Basis (Fin d) k K) (r n : ℕ)

theorem dedekind_pair (σ₁ σ₂ : K →ₐ[k] AlgebraicClosure k) (hne : σ₁ ≠ σ₂)
    (c₁ c₂ : AlgebraicClosure k) (h : ∀ j, c₁ * σ₁ (b j) + c₂ * σ₂ (b j) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hli := linearIndependent_algHom_toLinearMap k K (AlgebraicClosure k)
  have hinj : Function.Injective (![σ₁, σ₂] : Fin 2 → (K →ₐ[k] AlgebraicClosure k)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hli2 := hli.comp _ hinj
  rw [Fintype.linearIndependent_iff] at hli2
  have := hli2 ![c₁, c₂] (by
    apply b.ext
    intro j
    simp [Fin.sum_univ_two, h j])
  exact ⟨this 0, this 1⟩

/-- The linear form `∑ σ(b_j) X_{j,a,c}` as a polynomial over `k̄`. -/
def linPoly (σ : K →ₐ[k] AlgebraicClosure k) (a : Fin r) (c : Fin n) :
    MvPolynomial (Fin d × Fin r × Fin n) (AlgebraicClosure k) :=
  ∑ j, C (σ (b j)) * X (j, a, c)

/-- The `2r × n` matrix of linear forms attached to a pair of embeddings. -/
def pairMat (σ₁ σ₂ : K →ₐ[k] AlgebraicClosure k) :
    Matrix (Fin 2 × Fin r) (Fin n) (MvPolynomial (Fin d × Fin r × Fin n) (AlgebraicClosure k)) :=
  Matrix.of fun a c => if a.1 = 0 then linPoly b r n σ₁ a.2 c else linPoly b r n σ₂ a.2 c

theorem eval_linPoly (σ : K →ₐ[k] AlgebraicClosure k) (a : Fin r) (c : Fin n)
    (x : Fin d × Fin r × Fin n → AlgebraicClosure k) :
    eval x (linPoly b r n σ a c) = ∑ j, σ (b j) * x (j, a, c) := by
  simp [linPoly]

theorem pairMat_det_ne_zero {m : ℕ} (ρ : Fin m → Fin 2 × Fin r) (γ : Fin m → Fin n)
    (hρ : Function.Injective ρ) (hγ : Function.Injective γ)
    (σ₁ σ₂ : K →ₐ[k] AlgebraicClosure k) (hne : σ₁ ≠ σ₂) :
    ((pairMat b r n σ₁ σ₂).submatrix ρ γ).det ≠ 0 := by
  classical
  obtain ⟨u, v, hu1, hu2, hv1, hv2⟩ := exists_dual_pair (fun j => σ₁ (b j)) (fun j => σ₂ (b j))
    (fun c₁ c₂ h => dedekind_pair b σ₁ σ₂ hne c₁ c₂ h)
  let T : Matrix (Fin 2 × Fin r) (Fin n) (AlgebraicClosure k) :=
    fun a c => if ∃ i, ρ i = a ∧ γ i = c then 1 else 0
  let x : Fin d × Fin r × Fin n → AlgebraicClosure k :=
    fun i => u i.1 * T (0, i.2.1) i.2.2 + v i.1 * T (1, i.2.1) i.2.2
  have hT : ∀ a c, eval x (pairMat b r n σ₁ σ₂ a c) = T a c := by
    intro a c
    obtain ⟨a₁, a₂⟩ := a
    fin_cases a₁
    · simp only [pairMat, Matrix.of_apply]
      simp only [Fin.zero_eta, Fin.isValue, if_true]
      rw [eval_linPoly]
      have : ∑ j, σ₁ (b j) * x (j, a₂, c) =
          (∑ j, σ₁ (b j) * u j) * T (0, a₂) c + (∑ j, σ₁ (b j) * v j) * T (1, a₂) c := by
        simp only [x, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      have e1 : ∑ j, σ₁ (b j) * u j = 1 := hu1
      have e2 : ∑ j, σ₁ (b j) * v j = 0 := hv1
      simp [e1, e2]
    · simp only [pairMat, Matrix.of_apply]
      simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false]
      rw [eval_linPoly]
      have : ∑ j, σ₂ (b j) * x (j, a₂, c) =
          (∑ j, σ₂ (b j) * u j) * T (0, a₂) c + (∑ j, σ₂ (b j) * v j) * T (1, a₂) c := by
        simp only [x, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      have e1 : ∑ j, σ₂ (b j) * u j = 0 := hu2
      have e2 : ∑ j, σ₂ (b j) * v j = 1 := hv2
      simp [e1, e2]
  intro h0
  have h1 := congrArg (eval x) h0
  rw [RingHom.map_det] at h1
  have h2 : (eval x).mapMatrix ((pairMat b r n σ₁ σ₂).submatrix ρ γ) = (1 : Matrix (Fin m) (Fin m) _) := by
    ext i i'
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, hT, T]
    by_cases h : i = i'
    · subst h; rw [if_pos ⟨i, rfl, rfl⟩]; simp
    · rw [if_neg, Matrix.one_apply_ne h]
      rintro ⟨i'', h1, h2⟩
      exact h ((hρ h1).symm.trans (hγ h2))
  rw [h2, Matrix.det_one] at h1
  simp at h1

theorem exists_poly_rank' :
    ∃ P : MvPolynomial (Fin d × Fin r × Fin n) k, P ≠ 0 ∧
      ∀ A : Fin d → Matrix (Fin r) (Fin n) k,
        eval (fun i => A i.1 i.2.1 i.2.2) P ≠ 0 →
        ∀ σ₁ σ₂ : K →ₐ[k] AlgebraicClosure k, σ₁ ≠ σ₂ →
          (Matrix.of fun (a : Fin 2 × Fin r) (c : Fin n) =>
            (if a.1 = 0 then σ₁ else σ₂) (∑ j, b j * algebraMap k K (A j a.2 c)) :
              Matrix (Fin 2 × Fin r) (Fin n) (AlgebraicClosure k)).rank = min (2 * r) n := by
  classical
  obtain ⟨ρ⟩ : Nonempty (Fin (min (2 * r) n) ↪ Fin 2 × Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simp)
  obtain ⟨γ⟩ : Nonempty (Fin (min (2 * r) n) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simp)
  let Q : MvPolynomial (Fin d × Fin r × Fin n) (AlgebraicClosure k) :=
    ∏ p ∈ (Finset.univ : Finset ((K →ₐ[k] AlgebraicClosure k) × (K →ₐ[k] AlgebraicClosure k))).filter
      (fun p => p.1 ≠ p.2), ((pairMat b r n p.1 p.2).submatrix ρ γ).det
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
    pairMat_det_ne_zero b r n ρ γ ρ.injective γ.injective p.1 p.2 (Finset.mem_filter.1 hp).2
  obtain ⟨P, hP0, hP⟩ := exists_descend (k := k) Q hQ
  refine ⟨P, hP0, fun A hA σ₁ σ₂ hne => ?_⟩
  have hQA := hP _ hA
  let x : Fin d × Fin r × Fin n → AlgebraicClosure k :=
    fun i => algebraMap k (AlgebraicClosure k) (A i.1 i.2.1 i.2.2)
  have h1 : eval x Q ≠ 0 := hQA
  rw [map_prod] at h1
  have h12 := (Finset.prod_ne_zero_iff.1 h1) (σ₁, σ₂) (by simp [hne])
  rw [RingHom.map_det] at h12
  let N : Matrix (Fin 2 × Fin r) (Fin n) (AlgebraicClosure k) :=
    Matrix.of fun (a : Fin 2 × Fin r) (c : Fin n) =>
      (if a.1 = 0 then σ₁ else σ₂) (∑ j, b j * algebraMap k K (A j a.2 c))
  have hN : (pairMat b r n σ₁ σ₂).map (eval x) = N := by
    ext a c
    simp only [Matrix.map_apply, pairMat, Matrix.of_apply, N]
    split_ifs
    · rw [eval_linPoly]; simp [x]
    · rw [eval_linPoly]; simp [x]
  have h2 : ((eval x).mapMatrix ((pairMat b r n σ₁ σ₂).submatrix ρ γ)) =
      N.submatrix ρ γ := by
    rw [← hN]; ext i i'; simp
  rw [h2] at h12
  apply le_antisymm
  · exact le_min ((Matrix.rank_le_card_height N).trans_eq (by simp))
      ((Matrix.rank_le_card_width N).trans_eq (by simp))
  · calc min (2 * r) n = (N.submatrix ρ γ).rank := by
          rw [Matrix.rank_of_det_ne_zero h12]; simp
      _ ≤ N.rank := Matrix.rank_submatrix_le _ _ _

end Main

end Res

end Link

end KLOS

end
