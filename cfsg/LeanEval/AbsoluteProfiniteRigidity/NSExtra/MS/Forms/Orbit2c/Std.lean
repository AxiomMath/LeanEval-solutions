module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Forms
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.FormsWitt
public import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# O2c: the standard model `V = K^m ⊗ K^k` and the `≤ 16` class bound

BLUEPRINT-MSForms.md §3, node O2c (`comm2c_orbits_sesq`; centre scalar, commutant `Z₀ ≅ M_m(K)`,
`V = U ⊗ W`, `B = B_U ⊗ B_W`).  On `ι = Fin m × Fin k` let `stdAlg m k = {A ⊗ 1}` (`≅ M_m(K)`).
A nondegenerate form `B'` of kind `σ` (alternating, or hermitian) for which `stdAlg m k` is
stable under the adjoint involution has Gram matrix `gram B' = P ⊗ₖ Q` with `P ∈ GL_m`,
`Q ∈ GL_k` (the Gram matrix conjugates `stdAlg` into itself, so lies in
`N(stdAlg) = GL_m ⊗ GL_k` by Skolem–Noether).  The `N(stdAlg)`-classes of such Gram matrices
number `≤ 16`: `(P, Q)` have complementary kinds, `P` can be normalised to be hermitian or
(skew-)symmetric, and each kind has `≤ 4` congruence classes (`FormsWitt`; Witt).

## Main definitions
* `stdAlg m k`, `kronOneAlg m k`: the subalgebra / algebra embedding `A ↦ A ⊗ 1`.
* `GramAltOrHerm`, `StdCongr`, `CongR`, `SymOrAlt`: Gram-matrix versions of the form kinds and of
  congruence (under `N(stdAlg)`, resp. `GL_n`).
* `formOfGram σ G`: the sesquilinear form with Gram matrix `G`.

## Main results
* `exists_one_kron_of_commute`: the commutant of `{A ⊗ 1}` is `{1 ⊗ Q}`.
* `stdForm_gram_kron` (step (a)): `gram B' = P ⊗ₖ Q` with `P, Q` invertible.
* `exists_reps_sym`, `exists_reps_skew`, `exists_reps`: `≤ 2`, `≤ 2`, `≤ 4` congruence classes of
  symmetric / skew / symmetric-or-alternating invertible matrices.
* `exists_hilbert90`, `congR_one_of_herm`, `stdCongr_one_of_herm`: the hermitian case via Hilbert 90.
* `kron_class_bound`, `kron_class_bound_symm` (step (c)): `≤ 16` `StdCongr`-classes of tensor Gram
  matrices.
* `std_forms_class_bound`, `std_forms_class_bound_symm`: the `≤ 16` class bound for forms on the
  standard model.

Literature: Skolem–Noether; Aschbacher, Invent. Math. 76 (1984) and Kleidman–Liebeck, Ch. 4
(tensor-product family `𝒞₄`); Nikolov–Segal, Ann. of Math. 165 (2007) (arXiv 1102.3037);
Hilbert's Theorem 90.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix Kronecker

variable {K : Type} [Field K] [Fintype K]

/-- The subalgebra `{A ⊗ 1}` of `M_{m×k}(K)`, isomorphic to `M_m(K)`. -/
def stdAlg (m k : ℕ) : Subalgebra K (Matrix (Fin m × Fin k) (Fin m × Fin k) K) where
  carrier := {X | ∃ A : Matrix (Fin m) (Fin m) K, X = A ⊗ₖ (1 : Matrix (Fin k) (Fin k) K)}
  mul_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨A', rfl⟩
    exact ⟨A * A', by rw [← Matrix.mul_kronecker_mul, mul_one]⟩
  add_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨A', rfl⟩
    exact ⟨A + A', by rw [Matrix.add_kronecker]⟩
  algebraMap_mem' c := ⟨c • 1, by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]⟩

/-- `A ↦ A ⊗ 1` as a `K`-algebra map. -/
def kronOneAlg (m k : ℕ) : Matrix (Fin m) (Fin m) K →ₐ[K] Matrix (Fin m × Fin k) (Fin m × Fin k) K where
  toFun A := A ⊗ₖ (1 : Matrix (Fin k) (Fin k) K)
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, mul_one]
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker _ _ _
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker]

/-- `A ↦ A ⊗ 1` is injective on `M_m(K)` when `k > 0`. -/
theorem kronOneAlg_injective {m k : ℕ} (hk : 0 < k) :
    Function.Injective (kronOneAlg (K := K) m k) := by
  intro A B h
  ext i j
  have := congrFun (congrFun h (i, ⟨0, hk⟩)) (j, ⟨0, hk⟩)
  simpa [kronOneAlg, Matrix.kroneckerMap_apply, Matrix.one_apply] using this

/-- Matrices commuting with all `A ⊗ 1` are of the form `1 ⊗ Q`. -/
theorem exists_one_kron_of_commute {m k : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m × Fin k) (Fin m × Fin k) K)
    (h : ∀ A : Matrix (Fin m) (Fin m) K, M * (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) K)) =
      (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) K)) * M) :
    ∃ Q : Matrix (Fin k) (Fin k) K, M = (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ Q := by
  classical
  refine ⟨fun a b => M (⟨0, hm⟩, a) (⟨0, hm⟩, b), ?_⟩
  ext ⟨i, a⟩ ⟨p, b⟩
  have := congrFun (congrFun (h (Matrix.single p ⟨0, hm⟩ 1)) (i, a)) (⟨0, hm⟩, b)
  show _ = (1 : Matrix (Fin m) (Fin m) K) i p * M (⟨0, hm⟩, a) (⟨0, hm⟩, b)
  rw [Matrix.one_apply]
  by_cases hip : i = p <;>
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.single_apply, Matrix.one_apply, hip, eq_comm] at this ⊢ <;> simpa [eq_comm] using this

/-- Gram-matrix version of the kind of a form: alternating (`σ = id`) or hermitian
(`σ ≠ id` an involution). -/
def GramAltOrHerm {ι : Type} (σ : K →+* K) (G : Matrix ι ι K) : Prop :=
  (σ = RingHom.id K ∧ (∀ i, G i i = 0) ∧ ∀ i j, G j i = - G i j) ∨
    (σ ≠ RingHom.id K ∧ (∀ x, σ (σ x) = x) ∧ ∀ i j, G j i = σ (G i j))

/-- `G` and `G'` are congruent under `N(stdAlg m k)`: `G = nᵀ G' σ(n)` with `n = A ⊗ C`. -/
def StdCongr {m k : ℕ} (σ : K →+* K)
    (G G' : Matrix (Fin m × Fin k) (Fin m × Fin k) K) : Prop :=
  ∃ (A : Matrix (Fin m) (Fin m) K) (C : Matrix (Fin k) (Fin k) K), IsUnit A.det ∧ IsUnit C.det ∧
    G = (A ⊗ₖ C)ᵀ * G' * (A ⊗ₖ C).map σ

/-- General fact: if `B (X u) v = B u (Y v)` for a sesquilinear form `B`, then `Xᵀ * gram B = gram B *
Y.map σ`. -/
theorem transpose_mul_gram_of_adjoint {ι : Type} [Fintype ι] [DecidableEq ι] {σ : K →+* K}
    {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K} {X Y : Matrix ι ι K}
    (h : ∀ u v, B (X *ᵥ u) v = B u (Y *ᵥ v)) : Xᵀ * gram B = gram B * Y.map σ := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  rw [sesq_eq_gram, sesq_eq_gram] at this
  simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Pi.single_apply, Matrix.transpose_apply]
    at this ⊢
  simpa [mul_comm] using this

/-- **Step (a).**  A nondegenerate form of kind `σ` on `K^m ⊗ K^k` for which `stdAlg m k` is stable
under the adjoint has Gram matrix `P ⊗ₖ Q` with `P, Q` invertible.  Proof sketch: for
`A = E_{pq}` stability gives `(E_{qp} ⊗ 1) G = G (A'' ⊗ 1)`, so `G⁻¹ (stdAlg) G ⊆ stdAlg`;
conjugation by `G` is an automorphism of `stdAlg ≅ M_m(K)`, inner by Skolem–Noether
(`glConj_of_matrix_equiv` / `TauCeti.skolemNoether`), say by `P ⊗ 1`; then `(P⁻¹ ⊗ 1) G`
centralises `stdAlg`, hence is `1 ⊗ Q` (centraliser of `A ⊗ 1` is `1 ⊗ M_k`). -/
theorem stdForm_gram_kron {m k : ℕ} {σ : K →+* K}
    {B' : (Fin m × Fin k → K) →ₗ[K] (Fin m × Fin k → K) →ₛₗ[σ] K}
    (hnd : KeyThm.T1.ClassNum.NondegOn B' ⊤) (hst : IsStarStable B' (stdAlg m k)) :
    ∃ (P : Matrix (Fin m) (Fin m) K) (Q : Matrix (Fin k) (Fin k) K),
      IsUnit P.det ∧ IsUnit Q.det ∧ gram B' = P ⊗ₖ Q := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, 1, (by simp), (by simp), by ext ⟨i, _⟩; exact i.elim0⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, 1, (by simp), (by simp), by ext ⟨_, j⟩; exact j.elim0⟩
  set G := gram B' with hGdef
  have hGdet : IsUnit G.det := isUnit_iff_ne_zero.2 (gram_det_ne_zero hnd)
  have hGG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hGdet
  have hGG' : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hGdet
  let kr := kronOneAlg (K := K) m k
  have hconj : ∀ A, G⁻¹ * kr A * G ∈ kr.range := by
    intro A
    obtain ⟨Y, ⟨A', rfl⟩, hY⟩ := hst ((Aᵀ) ⊗ₖ (1 : Matrix (Fin k) (Fin k) K)) ⟨Aᵀ, rfl⟩
    have h1 := transpose_mul_gram_of_adjoint hY
    have hT : (Aᵀ ⊗ₖ (1 : Matrix (Fin k) (Fin k) K))ᵀ = A ⊗ₖ (1 : Matrix (Fin k) (Fin k) K) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      by_cases hab : a = b
      · subst hab; simp [Matrix.kroneckerMap_apply]
      · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hab, Ne.symm hab]
    rw [hT] at h1
    refine ⟨A'.map σ, ?_⟩
    have h2 : (A' ⊗ₖ (1 : Matrix (Fin k) (Fin k) K)).map σ =
        A'.map σ ⊗ₖ (1 : Matrix (Fin k) (Fin k) K) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      by_cases hab : a = b <;> simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hab]
    rw [h2] at h1
    show A'.map σ ⊗ₖ (1 : Matrix (Fin k) (Fin k) K) = _
    rw [← hGdef] at h1
    show _ = G⁻¹ * (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) K)) * G
    rw [mul_assoc, h1, ← mul_assoc, hGG, one_mul]
  let g : Matrix (Fin m × Fin k) (Fin m × Fin k) K →ₐ[K] Matrix (Fin m × Fin k) (Fin m × Fin k) K :=
    { toFun := fun X => G⁻¹ * X * G
      map_one' := by simp [hGG]
      map_mul' := fun X Y => by
        calc G⁻¹ * (X * Y) * G = G⁻¹ * X * (G * G⁻¹) * Y * G := by rw [hGG']; simp [mul_assoc]
          _ = _ := by simp [mul_assoc]
      map_zero' := by simp
      map_add' := fun X Y => by simp [mul_add, add_mul]
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hGG] }
  have hmem : ∀ A, g (kr A) ∈ kr.range := hconj
  let e := AlgEquiv.ofInjective kr (kronOneAlg_injective hk)
  let φ : Matrix (Fin m) (Fin m) K →ₐ[K] Matrix (Fin m) (Fin m) K :=
    e.symm.toAlgHom.comp ((g.comp kr).codRestrict kr.range hmem)
  have hφ : ∀ A, kr (φ A) = G⁻¹ * kr A * G := fun A => by
    have := e.apply_symm_apply ⟨g (kr A), hmem A⟩
    exact congrArg Subtype.val this
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨u, hu⟩ := TauCeti.skolemNoether K (A := Matrix (Fin m) (Fin m) K)
    (B := Matrix (Fin m) (Fin m) K) (AlgHom.id K _) φ
  have hcomm : ∀ A : Matrix (Fin m) (Fin m) K,
      (G * kr (u : Matrix (Fin m) (Fin m) K)) * kr A = kr A * (G * kr (u : Matrix (Fin m) (Fin m) K)) := by
    intro A
    have h1 := hφ A
    rw [hu A] at h1
    simp only [AlgHom.id_apply, map_mul] at h1
    have h3 : kr A * G = G * (kr u * kr A * kr (↑u⁻¹ : Matrix (Fin m) (Fin m) K)) := by
      rw [h1, ← mul_assoc, ← mul_assoc, hGG', one_mul]
    have h4 : kr (↑u⁻¹ : Matrix (Fin m) (Fin m) K) * kr (u : Matrix (Fin m) (Fin m) K) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have h5 : kr A * G * kr (u : Matrix (Fin m) (Fin m) K) =
        G * kr (u : Matrix (Fin m) (Fin m) K) * kr A := by
      rw [h3]
      calc G * (kr u * kr A * kr ↑u⁻¹) * kr u = G * kr u * kr A * (kr ↑u⁻¹ * kr u) := by
            simp only [mul_assoc]
        _ = _ := by rw [h4, mul_one]
    rw [← h5, mul_assoc]
  obtain ⟨Q, hQ⟩ := exists_one_kron_of_commute hm (G * kr (u : Matrix (Fin m) (Fin m) K)) hcomm
  have hGeq : G = (↑u⁻¹ : Matrix (Fin m) (Fin m) K) ⊗ₖ Q := by
    have h1 : G = G * kr (u : Matrix (Fin m) (Fin m) K) * kr (↑u⁻¹ : Matrix (Fin m) (Fin m) K) := by
      rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    rw [h1, hQ]
    show _ = _
    rw [show kr (↑u⁻¹ : Matrix (Fin m) (Fin m) K) =
      (↑u⁻¹ : Matrix (Fin m) (Fin m) K) ⊗ₖ (1 : Matrix (Fin k) (Fin k) K) from rfl,
      ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  have hPu : IsUnit (↑u⁻¹ : Matrix (Fin m) (Fin m) K).det :=
    (Matrix.isUnits_det_units u⁻¹)
  refine ⟨↑u⁻¹, Q, hPu, ?_, hGeq⟩
  have hd := hGdet
  rw [hGeq, Matrix.det_kronecker] at hd
  simp only [Fintype.card_fin] at hd
  exact (isUnit_pow_iff hm.ne').1 (isUnit_of_mul_isUnit_right hd)


/-- The form with Gram matrix `G`. -/
noncomputable def formOfGram {ι : Type} [Fintype ι] [DecidableEq ι] (σ : K →+* K)
    (G : Matrix ι ι K) : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K :=
  LinearMap.mk₂'ₛₗ (RingHom.id K) σ (fun u v => u ⬝ᵥ (G *ᵥ fun j => σ (v j)))
    (fun u w v => by simp [add_dotProduct])
    (fun c u v => by simp [smul_dotProduct])
    (fun u v w => by
      have : (fun j => σ ((v + w) j)) = (fun j => σ (v j)) + fun j => σ (w j) := by
        ext j; simp
      show u ⬝ᵥ (G *ᵥ fun j => σ ((v + w) j)) =
        (u ⬝ᵥ (G *ᵥ fun j => σ (v j))) + u ⬝ᵥ (G *ᵥ fun j => σ (w j))
      rw [this, Matrix.mulVec_add, dotProduct_add])
    (fun c u v => by
      have : (fun j => σ ((c • v) j)) = σ c • fun j => σ (v j) := by
        ext j; simp
      show u ⬝ᵥ (G *ᵥ fun j => σ ((c • v) j)) = σ c * (u ⬝ᵥ (G *ᵥ fun j => σ (v j)))
      rw [this, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul])

/-- `formOfGram σ G u v = u ⬝ᵥ (G *ᵥ σ ∘ v)`. -/
theorem formOfGram_apply {ι : Type} [Fintype ι] [DecidableEq ι] (σ : K →+* K)
    (G : Matrix ι ι K) (u v : ι → K) :
    formOfGram σ G u v = u ⬝ᵥ (G *ᵥ fun j => σ (v j)) := rfl


/-! ### Auxiliary results for `kron_class_bound` -/

/-- Congruence `M = Aᵀ M' σ(A)` of square matrices. -/
def CongR (σ : K →+* K) {n : ℕ} (M M' : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) K, IsUnit A.det ∧ M = Aᵀ * M' * A.map σ

/-- Congruence of matrices is symmetric. -/
theorem CongR.symm {σ : K →+* K} {n : ℕ} {M M' : Matrix (Fin n) (Fin n) K}
    (h : CongR σ M M') : CongR σ M' M := by
  obtain ⟨A, hA, rfl⟩ := h
  refine ⟨A⁻¹, Matrix.isUnit_nonsing_inv_det A hA, ?_⟩
  have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have h2 : (A⁻¹)ᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have h3 : A.map σ * A⁻¹.map σ = 1 := by
    rw [← Matrix.map_mul, h1, Matrix.map_one σ (map_zero σ) (map_one σ)]
  calc M' = ((A⁻¹)ᵀ * Aᵀ) * M' * (A.map σ * A⁻¹.map σ) := by rw [h2, h3]; simp
    _ = _ := by simp only [mul_assoc]

/-- Congruent factors give `StdCongr` tensors: `CongR P P'` and `CongR Q Q'` imply `StdCongr (P ⊗ Q)
(P' ⊗ Q')`. -/
theorem stdCongr_of_congR {m k : ℕ} {σ : K →+* K} {P P' : Matrix (Fin m) (Fin m) K}
    {Q Q' : Matrix (Fin k) (Fin k) K} (hP : CongR σ P P') (hQ : CongR σ Q Q') :
    StdCongr σ (P ⊗ₖ Q) (P' ⊗ₖ Q') := by
  obtain ⟨A, hA, rfl⟩ := hP
  obtain ⟨C, hC, rfl⟩ := hQ
  refine ⟨A, C, hA, hC, ?_⟩
  have hmap : (A ⊗ₖ C).map σ = A.map σ ⊗ₖ C.map σ := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.kroneckerMap_apply]
  have htr : (A ⊗ₖ C)ᵀ = Aᵀ ⊗ₖ Cᵀ := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.kroneckerMap_apply]
  rw [hmap, htr, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- If any three elements of `S` contain a `r`-related pair (`r` symmetric on `S`), then `S` is
covered by `r`-classes of at most two representatives. -/
theorem exists_two_reps {α : Type*} (S : Set α) (r : α → α → Prop)
    (hs : ∀ a ∈ S, ∀ b ∈ S, r a b → r b a)
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b ∨ r a c ∨ r b c) :
    ∃ R : Set α, R.Finite ∧ R.ncard ≤ 2 ∧ ∀ x ∈ S, ∃ y ∈ R, r x y := by
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha⟩ := hS
    by_cases hall : ∀ x ∈ S, r x a
    · exact ⟨{a}, Set.finite_singleton a, by simp, fun x hx => ⟨a, rfl, hall x hx⟩⟩
    · push Not at hall
      obtain ⟨b, hb, hba⟩ := hall
      refine ⟨{a, b}, Set.toFinite _, ?_, fun x hx => ?_⟩
      · exact (Set.ncard_insert_le a {b}).trans (by simp)
      · by_contra hcon
        push Not at hcon
        have hxa := hcon a (by simp)
        have hxb := hcon b (by simp)
        rcases h3 x hx a ha b hb with h | h | h
        · exact hxa h
        · exact hxb h
        · exact hba (hs a ha b hb h)
  · refine ⟨∅, Set.finite_empty, by simp, fun x hx => (hS ⟨x, hx⟩).elim⟩

/-- General fact: a nonzero matrix has a nonzero entry. -/
theorem exists_entry_ne_zero {p q : Type} {A : Matrix p q K} (hA : A ≠ 0) : ∃ i j, A i j ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hA (by ext i j; simp [hc])

/-- A nonzero pure tensor determines its factors up to a scalar. -/
theorem exists_smul_of_kron_eq {p q r s : Type} {A A' : Matrix p q K} {B B' : Matrix r s K}
    (hA : A ≠ 0) (hB : B ≠ 0) (h : A ⊗ₖ B = A' ⊗ₖ B') :
    ∃ c : K, A' = c • A ∧ c • B' = B := by
  obtain ⟨i0, j0, hij⟩ := exists_entry_ne_zero hA
  obtain ⟨a0, b0, hab⟩ := exists_entry_ne_zero hB
  have key : ∀ i j a b, A i j * B a b = A' i j * B' a b :=
    fun i j a b => congrFun (congrFun h (i, a)) (j, b)
  have hA'0 : A' i0 j0 * B' a0 b0 ≠ 0 := by rw [← key]; exact mul_ne_zero hij hab
  have hB'0 : B' a0 b0 ≠ 0 := right_ne_zero_of_mul hA'0
  have hfirst : A' = (B a0 b0 / B' a0 b0) • A := by
    ext i j
    have := key i j a0 b0
    have h2 : B a0 b0 / B' a0 b0 * A i j = A' i j := by
      rw [div_mul_eq_mul_div, div_eq_iff hB'0]; linear_combination this
    simpa using h2.symm
  refine ⟨_, hfirst, ?_⟩
  ext a b
  have := key i0 j0 a b
  rw [hfirst] at this
  simp only [Matrix.smul_apply, smul_eq_mul] at this ⊢
  refine (mul_left_cancel₀ hij ?_).symm
  linear_combination this

/-- Hilbert 90 for an involution of a field. -/
theorem exists_hilbert90 {σ : K →+* K} (hσ : ∀ x, σ (σ x) = x) (hne : σ ≠ RingHom.id K) {c : K}
    (hcc : σ c * c = 1) : ∃ l : K, l ≠ 0 ∧ σ l * c = l := by
  by_contra hcon
  push Not at hcon
  have key : ∀ y, y + c * σ y = 0 := by
    intro y
    by_contra h
    apply hcon (y + c * σ y) h
    rw [map_add, map_mul, hσ]
    linear_combination y * hcc
  have h1 := key 1
  rw [map_one] at h1
  apply hne
  ext y
  have h2 := key y
  have hc : c = -1 := by linear_combination h1
  rw [hc] at h2
  simp only [RingHom.id_apply]
  linear_combination -h2

/-- The Gram matrix of `formOfGram σ G` is `G`. -/
theorem gram_formOfGram {ι : Type} [Fintype ι] [DecidableEq ι] (σ : K →+* K)
    (G : Matrix ι ι K) : gram (formOfGram σ G) = G := by
  ext i j
  simp [gram, formOfGram_apply, Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite σ]

/-- Congruence `Aᵀ G σ(A)` corresponds to precomposing `formOfGram σ G` with `A`. -/
theorem formOfGram_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (σ : K →+* K)
    (G A : Matrix ι ι K) (u v : ι → K) :
    formOfGram σ (Aᵀ * G * A.map σ) u v = formOfGram σ G (A *ᵥ u) (A *ᵥ v) := by
  rw [formOfGram_apply, formOfGram_apply]
  have hmv : (fun j => σ ((A *ᵥ v) j)) = (A.map σ) *ᵥ (fun j => σ (v j)) := by
    ext j; exact RingHom.map_mulVec σ _ _ j
  rw [hmv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact (Matrix.dotProduct_mulVec _ _ _).symm

/-- If `formOfGram σ M'` is `formOfGram σ M` precomposed with a linear automorphism, then `M'` and `M`
are congruent. -/
theorem congR_of_equiv {n : ℕ} {σ : K →+* K} {M M' : Matrix (Fin n) (Fin n) K}
    (g : (Fin n → K) ≃ₗ[K] (Fin n → K))
    (hg : ∀ x y, formOfGram σ M' x y = formOfGram σ M (g x) (g y)) : CongR σ M' M := by
  set A := LinearMap.toMatrix' (g : (Fin n → K) →ₗ[K] (Fin n → K)) with hAdef
  have hgA : ∀ x, g x = A *ᵥ x := fun x => (LinearMap.toMatrix'_mulVec _ _).symm
  have hdet : IsUnit A.det := by
    have h1 : A * LinearMap.toMatrix' (g.symm : (Fin n → K) →ₗ[K] (Fin n → K)) = 1 := by
      rw [hAdef, ← LinearMap.toMatrix'_comp]
      have : (g : (Fin n → K) →ₗ[K] (Fin n → K)).comp (g.symm : (Fin n → K) →ₗ[K] (Fin n → K))
          = LinearMap.id := LinearMap.ext fun x => g.apply_symm_apply x
      rw [this, LinearMap.toMatrix'_id]
    exact Matrix.isUnit_det_of_right_inverse h1
  refine ⟨A, hdet, ?_⟩
  have h : formOfGram σ M' = formOfGram σ (Aᵀ * M * A.map σ) := by
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    rw [hg, hgA, hgA, formOfGram_mulVec]
  have h2 := congrArg gram h
  rwa [gram_formOfGram, gram_formOfGram] at h2

/-- `formOfGram σ G` is nondegenerate when `G` is invertible and `σ` is an involution. -/
theorem nondeg_formOfGram {n : ℕ} {σ : K →+* K} (hσ : ∀ x, σ (σ x) = x)
    {G : Matrix (Fin n) (Fin n) K} (hG : IsUnit G.det) : (formOfGram σ G).Nondegenerate := by
  constructor
  · intro x hx
    have h1 : ∀ w : Fin n → K, x ⬝ᵥ G *ᵥ w = 0 := fun w => by
      have := hx (fun j => σ (w j))
      simpa [formOfGram_apply, hσ] using this
    have h2 : Matrix.vecMul x G = Matrix.vecMul 0 G := by
      ext j
      have := h1 (Pi.single j 1)
      rw [Matrix.dotProduct_mulVec] at this
      simpa using this
    exact Matrix.vecMul_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det G).2 hG) h2
  · intro y hy
    have h1 : G *ᵥ (fun j => σ (y j)) = G *ᵥ 0 := by
      ext i
      have := hy (Pi.single i 1)
      simpa [formOfGram_apply] using this
    have h2 := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det G).2 hG) h1
    ext j
    have := congrFun h2 j
    have h3 : σ (σ (y j)) = σ 0 := by rw [show σ (y j) = 0 from this]
    simpa [hσ] using h3

/-- `formOfGram σ G` is hermitian when `G` is a hermitian matrix (`G j i = σ (G i j)`). -/
theorem formOfGram_herm {n : ℕ} {σ : K →+* K} (hσ : ∀ x, σ (σ x) = x)
    {G : Matrix (Fin n) (Fin n) K} (hG : ∀ i j, G j i = σ (G i j)) (x y : Fin n → K) :
    formOfGram σ G y x = σ (formOfGram σ G x y) := by
  simp only [formOfGram_apply, dotProduct, Matrix.mulVec, map_sum, map_mul, hσ, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hG j i]
  ring

/-- Nondegenerate hermitian matrices (for an involution `σ ≠ id`) are congruent to `1`. -/
theorem congR_one_of_herm {n : ℕ} {σ : K →+* K} (hσ : ∀ x, σ (σ x) = x)
    (hne : σ ≠ RingHom.id K) {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M.det)
    (hh : ∀ i j, M j i = σ (M i j)) : CongR σ M 1 := by
  obtain ⟨σe, hσe⟩ : ∃ σe : K ≃+* K, (σe : K →+* K) = σ :=
    ⟨RingEquiv.ofBijective σ ⟨σ.injective, fun y => ⟨σ y, hσ y⟩⟩, RingHom.ext fun _ => rfl⟩
  subst hσe
  have hne' : σe ≠ RingEquiv.refl K := by
    intro h; apply hne; ext y; simpa using congrArg (fun e : K ≃+* K => e y) h
  have hB : (formOfGram (σe : K →+* K) (1 : Matrix (Fin n) (Fin n) K)).Nondegenerate :=
    nondeg_formOfGram hσ (by simp)
  have hB' : (formOfGram (σe : K →+* K) M).Nondegenerate := nondeg_formOfGram hσ hM
  obtain ⟨g, hg⟩ := RandomGeneration.FormsWitt.hermitian_equiv σe hσ hne' hB hB'
    (formOfGram_herm hσ (fun i j => by simp [Matrix.one_apply, eq_comm]))
    (formOfGram_herm hσ hh)
  exact congR_of_equiv g hg

/-- The Gram form of a symmetric matrix is symmetric. -/
theorem isSymm_formOfGram {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (hT : Mᵀ = M) :
    LinearMap.BilinForm.IsSymm (formOfGram (RingHom.id K) M) := by
  have hG : ∀ i j, M j i = (RingHom.id K) (M i j) := fun i j => by
    have := congrFun (congrFun hT i) j
    simpa using this
  exact ⟨fun x y => by simpa using (formOfGram_herm (fun _ => rfl) hG y x)⟩

/-- General fact: for a skew-symmetric matrix `M` with zero diagonal, `x ⬝ᵥ M *ᵥ x = 0`. -/
theorem dotProduct_mulVec_self_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (hT : Mᵀ = -M)
    (hd : ∀ i, M i i = 0) (x : Fin n → K) : x ⬝ᵥ M *ᵥ x = 0 := by
  have hskew : ∀ i j, M j i = - M i j := fun i j => by
    have := congrFun (congrFun hT i) j
    simpa using this
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    show x i * (M i j * x j) + x j * (M j i * x i) = 0
    rw [hskew i j]; ring
  · rintro ⟨i, j⟩ _ hne heq
    apply hne
    have : j = i := congrArg Prod.fst heq
    subst this
    show x j * (M j j * x j) = 0
    rw [hd]; ring
  · intro p _; simp
  · intro p _; rfl

/-- The form of a skew-symmetric matrix with zero diagonal is alternating. -/
theorem isAlt_formOfGram {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (hT : Mᵀ = -M)
    (hd : ∀ i, M i i = 0) : (formOfGram (RingHom.id K) M).IsAlt := fun x => by
  simpa [formOfGram_apply] using dotProduct_mulVec_self_eq_zero hT hd x

/-- A `BilinEquiv` between Gram forms yields congruence of the Gram matrices. -/
theorem congR_of_bilinEquiv {n : ℕ} {M M' : Matrix (Fin n) (Fin n) K}
    (h : RandomGeneration.FormsWitt.BilinEquiv (formOfGram (RingHom.id K) M)
      (formOfGram (RingHom.id K) M')) : CongR (RingHom.id K) M M' := by
  obtain ⟨g, hg⟩ := h
  exact (congR_of_equiv g hg).symm

/-- Invertible symmetric `n × n` matrices fall into at most two congruence classes (`FormsWitt`). -/
theorem exists_reps_sym (n : ℕ) : ∃ R : Set (Matrix (Fin n) (Fin n) K), R.Finite ∧ R.ncard ≤ 2 ∧
    ∀ M : Matrix (Fin n) (Fin n) K, IsUnit M.det → Mᵀ = M →
      ∃ M' ∈ R, CongR (RingHom.id K) M M' := by
  obtain ⟨R, hf, hc, h⟩ := exists_two_reps {M : Matrix (Fin n) (Fin n) K | IsUnit M.det ∧ Mᵀ = M}
    (CongR (RingHom.id K)) (fun _ _ _ _ h => h.symm) (by
      rintro a ⟨ha, haT⟩ b ⟨hb, hbT⟩ c ⟨hc, hcT⟩
      have n1 := nondeg_formOfGram (σ := RingHom.id K) (fun _ => rfl) ha
      have n2 := nondeg_formOfGram (σ := RingHom.id K) (fun _ => rfl) hb
      have n3 := nondeg_formOfGram (σ := RingHom.id K) (fun _ => rfl) hc
      have s1 := isSymm_formOfGram haT
      have s2 := isSymm_formOfGram hbT
      have s3 := isSymm_formOfGram hcT
      by_cases h2 : (2 : K) = 0
      · rcases RandomGeneration.FormsWitt.symmetric_two_classes_char2 h2 n1 n2 n3 s1 s2 s3
          with h | h | h
        · exact Or.inl (congR_of_bilinEquiv h)
        · exact Or.inr (Or.inl (congR_of_bilinEquiv h))
        · exact Or.inr (Or.inr (congR_of_bilinEquiv h))
      · rcases RandomGeneration.FormsWitt.symmetric_two_classes h2 n1 n2 n3 s1 s2 s3
          with h | h | h
        · exact Or.inl (congR_of_bilinEquiv h)
        · exact Or.inr (Or.inl (congR_of_bilinEquiv h))
        · exact Or.inr (Or.inr (congR_of_bilinEquiv h)))
  exact ⟨R, hf, hc, fun M hM hT => h M ⟨hM, hT⟩⟩

/-- Invertible skew-symmetric matrices with zero diagonal fall into at most two congruence classes. -/
theorem exists_reps_skew (n : ℕ) : ∃ R : Set (Matrix (Fin n) (Fin n) K), R.Finite ∧ R.ncard ≤ 2 ∧
    ∀ M : Matrix (Fin n) (Fin n) K, IsUnit M.det → Mᵀ = -M → (∀ i, M i i = 0) →
      ∃ M' ∈ R, CongR (RingHom.id K) M M' := by
  obtain ⟨R, hf, hc, h⟩ := exists_two_reps
    {M : Matrix (Fin n) (Fin n) K | IsUnit M.det ∧ Mᵀ = -M ∧ ∀ i, M i i = 0}
    (CongR (RingHom.id K)) (fun _ _ _ _ h => h.symm) (by
      rintro a ⟨ha, haT, had⟩ b ⟨hb, hbT, hbd⟩ c _
      have n1 := nondeg_formOfGram (σ := RingHom.id K) (fun _ => rfl) ha
      have n2 := nondeg_formOfGram (σ := RingHom.id K) (fun _ => rfl) hb
      exact Or.inl (congR_of_bilinEquiv (RandomGeneration.FormsWitt.alternating_equiv n1 n2
        (isAlt_formOfGram haT had) (isAlt_formOfGram hbT hbd))))
  exact ⟨R, hf, hc, fun M hM hT hd => h M ⟨hM, hT, hd⟩⟩

/-- A square matrix is symmetric, or skew-symmetric with zero diagonal. -/
def SymOrAlt {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : Prop :=
  Mᵀ = M ∨ (Mᵀ = -M ∧ ∀ i, M i i = 0)

/-- A skew-symmetric matrix (`Mᵀ = -M`) is `SymOrAlt` (in characteristic 2 it is symmetric, otherwise
it has zero diagonal). -/
theorem symOrAlt_of_neg {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (h : Mᵀ = -M) : SymOrAlt M := by
  by_cases h2 : (2 : K) = 0
  · left
    rw [h]
    ext i j
    simp only [Matrix.neg_apply]
    exact neg_eq_of_add_eq_zero_left (by linear_combination (M i j) * h2)
  · right
    refine ⟨h, fun i => ?_⟩
    have := congrFun (congrFun h i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    have h3 : (2 : K) * M i i = 0 := by linear_combination this
    exact (mul_eq_zero.1 h3).resolve_left h2

/-- Invertible symmetric-or-alternating matrices fall into at most four congruence classes. -/
theorem exists_reps (n : ℕ) : ∃ R : Set (Matrix (Fin n) (Fin n) K), R.Finite ∧ R.ncard ≤ 4 ∧
    ∀ M : Matrix (Fin n) (Fin n) K, IsUnit M.det → SymOrAlt M →
      ∃ M' ∈ R, CongR (RingHom.id K) M M' := by
  obtain ⟨R₁, hf₁, hc₁, h₁⟩ := exists_reps_sym (K := K) n
  obtain ⟨R₂, hf₂, hc₂, h₂⟩ := exists_reps_skew (K := K) n
  refine ⟨R₁ ∪ R₂, hf₁.union hf₂, (Set.ncard_union_le _ _).trans (by omega), fun M hM hk => ?_⟩
  rcases hk with hT | ⟨hT, hd⟩
  · obtain ⟨M', hM', h⟩ := h₁ M hM hT
    exact ⟨M', Or.inl hM', h⟩
  · obtain ⟨M', hM', h⟩ := h₂ M hM hT hd
    exact ⟨M', Or.inr hM', h⟩

/-- If `P ⊗ Q` is alternating with `P, Q` invertible, then `P` and `Q` are each symmetric or
alternating. -/
theorem symOrAlt_of_kron_alt {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0)
    {P : Matrix (Fin m) (Fin m) K} {Q : Matrix (Fin k) (Fin k) K} (hP : IsUnit P.det)
    (hQ : IsUnit Q.det) (hG : ∀ i j, (P ⊗ₖ Q) j i = - (P ⊗ₖ Q) i j) :
    SymOrAlt P ∧ SymOrAlt Q := by
  haveI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  have hP0 : P ≠ 0 := by
    rintro rfl; simp at hP
  have hQ0 : Q ≠ 0 := by
    rintro rfl; simp at hQ
  have hkr : Pᵀ ⊗ₖ Qᵀ = P ⊗ₖ (-Q) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have := hG (i, a) (j, b)
    simp only [Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.neg_apply] at this ⊢
    rw [this]; ring
  obtain ⟨c, hc1, hc2⟩ := exists_smul_of_kron_eq hP0 (neg_ne_zero.2 hQ0) hkr.symm
  obtain ⟨i0, j0, hij⟩ := exists_entry_ne_zero hP0
  have hcc : c * c = 1 := by
    have h1 : P = (c * c) • P := by
      conv_lhs => rw [← Matrix.transpose_transpose P, hc1]
      rw [Matrix.transpose_smul, hc1, smul_smul]
    have := congrFun (congrFun h1 i0) j0
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hij (by linear_combination -this)
  rcases mul_self_eq_one_iff.1 hcc with rfl | rfl
  · simp only [one_smul] at hc1 hc2
    exact ⟨Or.inl hc1, symOrAlt_of_neg hc2⟩
  · simp only [neg_smul, one_smul] at hc1 hc2
    exact ⟨symOrAlt_of_neg hc1, Or.inl (neg_inj.1 hc2)⟩

/-- A hermitian Gram matrix `P ⊗ Q` (`σ ≠ id` an involution, `P, Q` invertible) is `StdCongr` to `1`. -/
theorem stdCongr_one_of_herm {m k : ℕ} {σ : K →+* K} (hm : m ≠ 0) (hk : k ≠ 0)
    (hσ : ∀ x, σ (σ x) = x) (hne : σ ≠ RingHom.id K)
    {P : Matrix (Fin m) (Fin m) K} {Q : Matrix (Fin k) (Fin k) K} (hP : IsUnit P.det)
    (hQ : IsUnit Q.det) (hG : ∀ i j, (P ⊗ₖ Q) j i = σ ((P ⊗ₖ Q) i j)) :
    StdCongr σ (P ⊗ₖ Q) 1 := by
  haveI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  have hP0 : P ≠ 0 := by
    rintro rfl; simp at hP
  have hQ0 : Q ≠ 0 := by
    rintro rfl; simp at hQ
  have hkr : Pᵀ ⊗ₖ Qᵀ = P.map σ ⊗ₖ Q.map σ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have := hG (i, a) (j, b)
    simpa [Matrix.kroneckerMap_apply] using this
  obtain ⟨c, hc1, hc2⟩ := exists_smul_of_kron_eq (Matrix.transpose_eq_zero.not.2 hP0)
    (Matrix.transpose_eq_zero.not.2 hQ0) hkr
  obtain ⟨i0, j0, hij⟩ := exists_entry_ne_zero hP0
  have he : ∀ i j, σ (P i j) = c * P j i := fun i j => by
    have := congrFun (congrFun hc1 i) j
    simpa using this
  have hf : ∀ a b, c * σ (Q a b) = Q b a := fun a b => by
    have := congrFun (congrFun hc2 a) b
    simpa using this
  have hcc : σ c * c = 1 := by
    have h1 : P i0 j0 = σ c * c * P i0 j0 :=
      calc P i0 j0 = σ (σ (P i0 j0)) := (hσ _).symm
        _ = σ (c * P j0 i0) := by rw [he]
        _ = _ := by rw [map_mul, he]; ring
    exact mul_right_cancel₀ hij (by linear_combination -h1)
  obtain ⟨l, hl0, hl⟩ := exists_hilbert90 hσ hne hcc
  have hsl : (σ l)⁻¹ = l⁻¹ * c := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_assoc, mul_comm (σ l) l⁻¹, mul_assoc, hl, inv_mul_cancel₀ hl0]
  have hP1 : IsUnit (l • P).det := by
    rw [Matrix.det_smul]; exact (IsUnit.pow _ (isUnit_iff_ne_zero.2 hl0)).mul hP
  have hQ1 : IsUnit (l⁻¹ • Q).det := by
    rw [Matrix.det_smul]; exact (IsUnit.pow _ (isUnit_iff_ne_zero.2 (inv_ne_zero hl0))).mul hQ
  have hPc : CongR σ (l • P) 1 := congR_one_of_herm hσ hne hP1 (fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, he i j]
    linear_combination (-(P j i)) * hl)
  have hQc : CongR σ (l⁻¹ • Q) 1 := congR_one_of_herm hσ hne hQ1 (fun a b => by
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hsl, ← hf a b]
    ring)
  have h := stdCongr_of_congR hPc hQc
  rw [Matrix.one_kronecker_one, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
    mul_inv_cancel₀ hl0, one_smul] at h
  exact h

/-- **Step (c).**  Gram matrices `P ⊗ₖ Q` (`P, Q` invertible) of kind `σ` lie in `≤ 16`
`StdCongr`-classes.  Proof sketch: if `P ⊗ Q` is alternating (`σ = id`) then
`Pᵀ = cP`, `Qᵀ = -c⁻¹Q` for a scalar `c` (a pure tensor identity `A ⊗ B = A' ⊗ B'` forces
`A' = cA`), `c² = 1`; so `(P,Q)` are (symmetric, skew), (skew, symmetric) or in characteristic 2
both symmetric with one alternating.  Symmetric nondegenerate forms have `≤ 2` congruence classes
(`FormsWitt.symmetric_two_classes`, `symmetric_two_classes_char2`), alternating exactly one
(`alternating_equiv`); so `≤ 4 × 4` pairs.  If hermitian: `Pᵀ = c σ(P)` with `c σ(c) = 1`; by
Hilbert 90 rescale `P ↦ λP`, `Q ↦ λ⁻¹Q` so that `P` (then `Q`) is hermitian; one class each
(`FormsWitt.hermitian_equiv`). -/
theorem kron_class_bound (m k : ℕ) (σ : K →+* K) :
    ∃ R : Set (Matrix (Fin m × Fin k) (Fin m × Fin k) K), Nat.card R ≤ 16 ∧
      ∀ (P : Matrix (Fin m) (Fin m) K) (Q : Matrix (Fin k) (Fin k) K), IsUnit P.det →
        IsUnit Q.det → GramAltOrHerm σ (P ⊗ₖ Q) → ∃ G'' ∈ R, StdCongr σ (P ⊗ₖ Q) G'' := by
  classical
  by_cases hmk : m = 0 ∨ k = 0
  · refine ⟨{0}, by simp, fun P Q _ _ _ => ⟨0, rfl, 1, 1, by simp, by simp, ?_⟩⟩
    have hempty : IsEmpty (Fin m × Fin k) := by rcases hmk with rfl | rfl <;> infer_instance
    ext i; exact (hempty.false i).elim
  push Not at hmk
  obtain ⟨hm, hk⟩ := hmk
  by_cases hσ : σ = RingHom.id K
  · subst hσ
    obtain ⟨Rm, hRmf, hRmc, hRm⟩ := exists_reps (K := K) m
    obtain ⟨Rk, hRkf, hRkc, hRk⟩ := exists_reps (K := K) k
    refine ⟨(fun p => p.1 ⊗ₖ p.2) '' (Rm ×ˢ Rk), ?_, ?_⟩
    · rw [Nat.card_coe_set_eq]
      calc ((fun p => p.1 ⊗ₖ p.2) '' (Rm ×ˢ Rk)).ncard ≤ (Rm ×ˢ Rk).ncard :=
            Set.ncard_image_le (hRmf.prod hRkf)
        _ = Rm.ncard * Rk.ncard := Set.ncard_prod
        _ ≤ 4 * 4 := Nat.mul_le_mul hRmc hRkc
    · intro P Q hP hQ hG
      rcases hG with ⟨_, _, hG⟩ | ⟨hne, _⟩
      swap
      · exact absurd rfl hne
      obtain ⟨kP, kQ⟩ := symOrAlt_of_kron_alt hm hk hP hQ hG
      obtain ⟨P', hP', hcP⟩ := hRm P hP kP
      obtain ⟨Q', hQ', hcQ⟩ := hRk Q hQ kQ
      exact ⟨P' ⊗ₖ Q', ⟨(P', Q'), ⟨hP', hQ'⟩, rfl⟩, stdCongr_of_congR hcP hcQ⟩
  · refine ⟨{1}, by simp, fun P Q hP hQ hG => ?_⟩
    rcases hG with ⟨h, _⟩ | ⟨_, hinv, hG⟩
    · exact absurd h hσ
    · exact ⟨1, Set.mem_singleton _, stdCongr_one_of_herm hm hk hinv hσ hP hQ hG⟩


/-- The Gram matrix of an alternating-or-hermitian form is `GramAltOrHerm`. -/
theorem gramAltOrHerm_gram {ι : Type} [Fintype ι] [DecidableEq ι] {σ : K →+* K}
    {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K} (hB : IsAltOrHerm σ B) : GramAltOrHerm σ (gram B) := by
  rcases hB with ⟨h, hu⟩ | ⟨h, hi, hh⟩
  · refine Or.inl ⟨h, fun i => hu _, fun i j => ?_⟩
    have := hu (Pi.single i 1 + Pi.single j 1)
    simp only [map_add, LinearMap.add_apply, hu, zero_add, add_zero] at this
    show B (Pi.single j 1) (Pi.single i 1) = - B (Pi.single i 1) (Pi.single j 1)
    linear_combination this
  · exact Or.inr ⟨h, hi, fun i j => hh _ _⟩


/-- `A ⊗ C` with `A, C` invertible lies in the normaliser of `stdAlg m k`. -/
theorem kron_mem_normSet {m k : ℕ} {A : Matrix (Fin m) (Fin m) K} {C : Matrix (Fin k) (Fin k) K}
    (hA : IsUnit A.det) (hC : IsUnit C.det) (n : GL (Fin m × Fin k) K)
    (hn : (n : Matrix (Fin m × Fin k) (Fin m × Fin k) K) = A ⊗ₖ C) :
    n ∈ normSet ((stdAlg m k : Subalgebra K _) : Set (Matrix (Fin m × Fin k) (Fin m × Fin k) K)) := by
  have hinv : ((n⁻¹ : GL (Fin m × Fin k) K) : Matrix (Fin m × Fin k) (Fin m × Fin k) K) =
      A⁻¹ ⊗ₖ C⁻¹ := by
    rw [Matrix.coe_units_inv, hn, Matrix.inv_kronecker]
  have hAA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hA
  have hAA' : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hA
  have hCC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul _ hC
  have hCC' : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv _ hC
  intro X
  constructor
  · rintro ⟨A', rfl⟩
    refine ⟨A * A' * A⁻¹, ?_⟩
    show _ = _
    rw [hn, hinv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, hCC']
  · rintro ⟨A', hA'⟩
    have h1 : ((n⁻¹ : GL (Fin m × Fin k) K) : Matrix (Fin m × Fin k) (Fin m × Fin k) K) * n = 1 :=
      Units.inv_mul n
    have hX : X = ((n⁻¹ : GL (Fin m × Fin k) K) : Matrix (Fin m × Fin k) (Fin m × Fin k) K) *
        ((n : Matrix (Fin m × Fin k) (Fin m × Fin k) K) * X *
          ((n⁻¹ : GL (Fin m × Fin k) K) : Matrix (Fin m × Fin k) (Fin m × Fin k) K)) * n := by
      calc X = (((n⁻¹ : GL (Fin m × Fin k) K) : Matrix (Fin m × Fin k) (Fin m × Fin k) K) * n) * X *
            (((n⁻¹ : GL (Fin m × Fin k) K) : Matrix (Fin m × Fin k) (Fin m × Fin k) K) * n) := by
            rw [h1]; simp
        _ = _ := by simp only [mul_assoc]
    refine ⟨A⁻¹ * A' * A, ?_⟩
    rw [hX, hA', hinv, hn, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, hCC]


/-- **Forms on the standard model.**  Nondegenerate forms of kind `σ` on `K^m ⊗ K^k` for which
`stdAlg m k` is adjoint-stable lie in `≤ 16` classes under `N(stdAlg m k)`. -/
theorem std_forms_class_bound (m k : ℕ) (σ : K →+* K) :
    ∃ R : Set ((Fin m × Fin k → K) →ₗ[K] (Fin m × Fin k → K) →ₛₗ[σ] K), Nat.card R ≤ 16 ∧
      ∀ B' : (Fin m × Fin k → K) →ₗ[K] (Fin m × Fin k → K) →ₛₗ[σ] K, IsAltOrHerm σ B' →
        KeyThm.T1.ClassNum.NondegOn B' ⊤ → IsStarStable B' (stdAlg m k) →
        ∃ B'' ∈ R, ∃ n ∈ normSet ((stdAlg m k : Subalgebra K _) :
          Set (Matrix (Fin m × Fin k) (Fin m × Fin k) K)), ∀ u v,
          B' u v = B'' ((n : Matrix _ _ K) *ᵥ u) ((n : Matrix _ _ K) *ᵥ v) := by
  classical
  obtain ⟨R₀, hR₀, hcl⟩ := kron_class_bound (K := K) m k σ
  refine ⟨formOfGram σ '' R₀, ?_, ?_⟩
  · haveI : Finite R₀ := Finite.of_injective (fun x : R₀ => x.1) Subtype.val_injective
    haveI : Finite (formOfGram σ '' R₀) := Set.Finite.image _ (Set.toFinite R₀)
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_image_le (Set.toFinite R₀)).trans (by rwa [← Nat.card_coe_set_eq])
  · intro B' hB' hnd hst
    obtain ⟨P, Q, hP, hQ, hgram⟩ := stdForm_gram_kron hnd hst
    have hG : GramAltOrHerm σ (P ⊗ₖ Q) := hgram ▸ gramAltOrHerm_gram hB'
    obtain ⟨G'', hG'', A, C, hA, hC, hG⟩ := hcl P Q hP hQ hG
    have hdet : IsUnit (A ⊗ₖ C).det := by
      rw [Matrix.det_kronecker]; exact (hA.pow _).mul (hC.pow _)
    let n : GL (Fin m × Fin k) K := Matrix.GeneralLinearGroup.mk'' (A ⊗ₖ C) hdet
    have hn : (n : Matrix (Fin m × Fin k) (Fin m × Fin k) K) = A ⊗ₖ C := rfl
    refine ⟨formOfGram σ G'', ⟨G'', hG'', rfl⟩, n, kron_mem_normSet hA hC n hn, fun u v => ?_⟩
    rw [sesq_eq_gram B' u v, hgram, hG, hn, formOfGram_apply]
    have hmv : (fun j => σ (((A ⊗ₖ C) *ᵥ v) j)) = ((A ⊗ₖ C).map σ) *ᵥ (fun j => σ (v j)) := by
      ext j; exact RingHom.map_mulVec σ _ _ j
    rw [hmv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact (Matrix.dotProduct_mulVec _ _ _).symm

/-- If `P ⊗ Q` is symmetric (`P`, `Q` invertible) then `P` and `Q` are each symmetric, or
skew-symmetric with zero diagonal. -/
theorem symOrAlt_of_kron_symm {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0)
    {P : Matrix (Fin m) (Fin m) K} {Q : Matrix (Fin k) (Fin k) K} (hP : IsUnit P.det)
    (hQ : IsUnit Q.det) (hG : ∀ i j, (P ⊗ₖ Q) j i = (P ⊗ₖ Q) i j) :
    SymOrAlt P ∧ SymOrAlt Q := by
  haveI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  have hP0 : P ≠ 0 := by
    rintro rfl; simp at hP
  have hQ0 : Q ≠ 0 := by
    rintro rfl; simp at hQ
  have hkr : P ⊗ₖ Q = Pᵀ ⊗ₖ Qᵀ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have := hG (i, a) (j, b)
    simp only [Matrix.kroneckerMap_apply, Matrix.transpose_apply] at this ⊢
    exact this.symm
  obtain ⟨c, hc1, hc2⟩ := exists_smul_of_kron_eq hP0 hQ0 hkr
  obtain ⟨i0, j0, hij⟩ := exists_entry_ne_zero hP0
  have hcc : c * c = 1 := by
    have h1 : P = (c * c) • P := by
      conv_lhs => rw [← Matrix.transpose_transpose P, hc1]
      rw [Matrix.transpose_smul, hc1, smul_smul]
    have := congrFun (congrFun h1 i0) j0
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hij (by linear_combination -this)
  rcases mul_self_eq_one_iff.1 hcc with rfl | rfl
  · simp only [one_smul] at hc1 hc2
    exact ⟨Or.inl hc1, Or.inl hc2⟩
  · simp only [neg_smul, one_smul] at hc1 hc2
    exact ⟨symOrAlt_of_neg hc1, symOrAlt_of_neg (neg_eq_iff_eq_neg.1 hc2)⟩

/-- **Step (c), symmetric kind.**  Symmetric Gram matrices `P ⊗ₖ Q` (`P, Q` invertible) lie in
`≤ 16` `StdCongr`-classes (for `σ = id`). -/
theorem kron_class_bound_symm (m k : ℕ) :
    ∃ R : Set (Matrix (Fin m × Fin k) (Fin m × Fin k) K), Nat.card R ≤ 16 ∧
      ∀ (P : Matrix (Fin m) (Fin m) K) (Q : Matrix (Fin k) (Fin k) K), IsUnit P.det →
        IsUnit Q.det → (∀ i j, (P ⊗ₖ Q) j i = (P ⊗ₖ Q) i j) →
        ∃ G'' ∈ R, StdCongr (RingHom.id K) (P ⊗ₖ Q) G'' := by
  classical
  by_cases hmk : m = 0 ∨ k = 0
  · refine ⟨{0}, by simp, fun P Q _ _ _ => ⟨0, rfl, 1, 1, by simp, by simp, ?_⟩⟩
    have hempty : IsEmpty (Fin m × Fin k) := by rcases hmk with rfl | rfl <;> infer_instance
    ext i; exact (hempty.false i).elim
  push Not at hmk
  obtain ⟨hm, hk⟩ := hmk
  obtain ⟨Rm, hRmf, hRmc, hRm⟩ := exists_reps (K := K) m
  obtain ⟨Rk, hRkf, hRkc, hRk⟩ := exists_reps (K := K) k
  refine ⟨(fun p => p.1 ⊗ₖ p.2) '' (Rm ×ˢ Rk), ?_, ?_⟩
  · rw [Nat.card_coe_set_eq]
    calc ((fun p => p.1 ⊗ₖ p.2) '' (Rm ×ˢ Rk)).ncard ≤ (Rm ×ˢ Rk).ncard :=
          Set.ncard_image_le (hRmf.prod hRkf)
      _ = Rm.ncard * Rk.ncard := Set.ncard_prod
      _ ≤ 4 * 4 := Nat.mul_le_mul hRmc hRkc
  · intro P Q hP hQ hG
    obtain ⟨kP, kQ⟩ := symOrAlt_of_kron_symm hm hk hP hQ hG
    obtain ⟨P', hP', hcP⟩ := hRm P hP kP
    obtain ⟨Q', hQ', hcQ⟩ := hRk Q hQ kQ
    exact ⟨P' ⊗ₖ Q', ⟨(P', Q'), ⟨hP', hQ'⟩, rfl⟩, stdCongr_of_congR hcP hcQ⟩

/-- **Symmetric forms on the standard model.**  Nondegenerate symmetric bilinear forms on
`K^m ⊗ K^k` for which `stdAlg m k` is adjoint-stable lie in `≤ 16` classes under
`N(stdAlg m k)`. -/
theorem std_forms_class_bound_symm (m k : ℕ) :
    ∃ R : Set ((Fin m × Fin k → K) →ₗ[K] (Fin m × Fin k → K) →ₛₗ[RingHom.id K] K),
      Nat.card R ≤ 16 ∧
      ∀ B' : (Fin m × Fin k → K) →ₗ[K] (Fin m × Fin k → K) →ₛₗ[RingHom.id K] K,
        (∀ u v, B' v u = B' u v) →
        KeyThm.T1.ClassNum.NondegOn B' ⊤ → IsStarStable B' (stdAlg m k) →
        ∃ B'' ∈ R, ∃ n ∈ normSet ((stdAlg m k : Subalgebra K _) :
          Set (Matrix (Fin m × Fin k) (Fin m × Fin k) K)), ∀ u v,
          B' u v = B'' ((n : Matrix _ _ K) *ᵥ u) ((n : Matrix _ _ K) *ᵥ v) := by
  classical
  obtain ⟨R₀, hR₀, hcl⟩ := kron_class_bound_symm (K := K) m k
  refine ⟨formOfGram (RingHom.id K) '' R₀, ?_, ?_⟩
  · haveI : Finite R₀ := Finite.of_injective (fun x : R₀ => x.1) Subtype.val_injective
    haveI : Finite (formOfGram (RingHom.id K) '' R₀) := Set.Finite.image _ (Set.toFinite R₀)
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_image_le (Set.toFinite R₀)).trans (by rwa [← Nat.card_coe_set_eq])
  · intro B' hB' hnd hst
    obtain ⟨P, Q, hP, hQ, hgram⟩ := stdForm_gram_kron hnd hst
    have hG : ∀ i j, (P ⊗ₖ Q) j i = (P ⊗ₖ Q) i j := fun i j => by
      rw [← hgram]; exact hB' _ _
    obtain ⟨G'', hG'', A, C, hA, hC, hG⟩ := hcl P Q hP hQ hG
    have hdet : IsUnit (A ⊗ₖ C).det := by
      rw [Matrix.det_kronecker]; exact (hA.pow _).mul (hC.pow _)
    let n : GL (Fin m × Fin k) K := Matrix.GeneralLinearGroup.mk'' (A ⊗ₖ C) hdet
    have hn : (n : Matrix (Fin m × Fin k) (Fin m × Fin k) K) = A ⊗ₖ C := rfl
    refine ⟨formOfGram (RingHom.id K) G'', ⟨G'', hG'', rfl⟩, n, kron_mem_normSet hA hC n hn,
      fun u v => ?_⟩
    rw [sesq_eq_gram B' u v, hgram, hG, hn, formOfGram_apply]
    have hmv : (fun j => (RingHom.id K) (((A ⊗ₖ C) *ᵥ v) j)) =
        ((A ⊗ₖ C).map (RingHom.id K)) *ᵥ (fun j => (RingHom.id K) (v j)) := by
      ext j; exact RingHom.map_mulVec (RingHom.id K) _ _ j
    rw [hmv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact (Matrix.dotProduct_mulVec _ _ _).symm

end NikolovSegal.MS.Forms
