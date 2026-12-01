module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2b.Twist
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2b.Core
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Forms
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.RedComm
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.OrbitDefs

/-!
# O2b: field centres as adjointable subalgebras

BLUEPRINT-MSForms.md §3, node O2b (`ctr2b_orbits_sesq`).  For an alternating or hermitian
`σ`-sesquilinear form `B` on `K^ι` (non-degenerate), a star-stable commutative reduced subalgebra
`C ≤ M_ι(K)` carries the adjoint involution `adjC : C → C`, `B (x u) v = B u (adjC x v)`, which is
a ring automorphism of order `≤ 2` restricting to `σ` on `K`.  When `C` is a field this identifies
`C ↪ End_K V` with the data of `Twist.lean`, and two such centres of equal `K`-dimension and equal
self-adjointness are conjugate by an isometry (Skolem–Noether type argument + classification of
`E`-forms).

## Main definitions
* `adjC`, `adjEquiv`: the adjoint on a star-stable subalgebra, as a map and as a ring automorphism.
* `glOfLinEquiv`, `ctrRho`: matrix of a linear automorphism of `K^ι`; the embedding `C →ₐ End_K K^ι`.

## Main results
* `IsAltOrHerm.exists_eps`: reflexivity constant `ε` with `B v u = ε σ (B u v)`.
* `isField_of_noIdem`: reduced commutative non-scalar subalgebras without idempotents are fields.
* `adjC_kind`: the adjoint is trivial (and `B` alternating) or non-trivial (and `B` is `ε`-hermitian
  up to a scalar `θ`).
* `conj_of_field_data`, `ctr2b_conj`: conjugacy of centres of the same type under `isomGL B`.

Literature: Aschbacher, Invent. Math. 76 (1984); Kleidman–Liebeck, Ch. 4 (the field-extension
family `𝒞₃`); Skolem–Noether theorem; Nikolov–Segal, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

section Refl

variable {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}

/-- For an alternating or hermitian form the form automorphism is an involution: `σ (σ x) = x`. -/
theorem IsAltOrHerm.sigma_sq (hB : IsAltOrHerm σ B) (x : K) : σ (σ x) = x := by
  rcases hB with ⟨h, -⟩ | ⟨-, h, -⟩
  · simp [h]
  · exact h x

/-- The reflexivity constant of an alternating or hermitian form. -/
theorem IsAltOrHerm.exists_eps (hB : IsAltOrHerm σ B) :
    ∃ ε : K, ((ε = 1 ∧ σ ≠ RingHom.id K) ∨ (ε = -1 ∧ σ = RingHom.id K ∧ ∀ u, B u u = 0)) ∧
      ∀ u v, B v u = ε * σ (B u v) := by
  rcases hB with ⟨h, hA⟩ | ⟨h, -, hh⟩
  · refine ⟨-1, Or.inr ⟨rfl, h, hA⟩, fun u v => ?_⟩
    have := hA (u + v)
    simp only [map_add, LinearMap.add_apply, hA u, hA v, zero_add, add_zero] at this
    subst h
    simp only [RingHom.id_apply, neg_mul, one_mul]
    exact eq_neg_of_add_eq_zero_left this
  · exact ⟨1, Or.inl ⟨rfl, h⟩, fun u v => by simp [hh u v]⟩

/-- Nondegeneracy on the right: if `B u v = 0` for all `u` then `v = 0` (from nondegeneracy on `⊤` and
reflexivity). -/
theorem IsAltOrHerm.right_nondeg (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    (v : ι → K) (hv : ∀ u, B u v = 0) : v = 0 := by
  obtain ⟨ε, -, hε⟩ := hB.exists_eps
  exact hnd v trivial fun w _ => by rw [hε w v, hv w]; simp

/-- Nondegeneracy on the left: if `B u v = 0` for all `v` then `u = 0`. -/
theorem IsAltOrHerm.left_nondeg (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    (u : ι → K) (hu : ∀ v, B u v = 0) : u = 0 :=
  hnd u trivial fun w _ => hu w

end Refl

/-- A reduced commutative subalgebra of matrices without nontrivial idempotents, not consisting of
scalars, is a field. -/
theorem isField_of_noIdem {C : Subalgebra K (Matrix ι ι K)} (hC : IsRedComm C)
    (hI : ¬ HasNontrivIdem C) (hS : ¬ IsScalarAlg C) : IsField C := by
  refine ⟨?_, fun a b => Subtype.ext (hC.1 _ a.2 _ b.2), ?_⟩
  · refine ⟨0, 1, fun h => hS fun X hX => ⟨0, ?_⟩⟩
    have h10 : (1 : Matrix ι ι K) = 0 := by
      have := congrArg (fun x : C => (x : Matrix ι ι K)) h
      exact this.symm
    haveI := subsingleton_of_zero_eq_one h10.symm
    exact Subsingleton.elim _ _
  · intro a ha
    haveI : Finite C := inferInstance
    obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => a ^ k)
    have key : ∃ i d : ℕ, 0 < d ∧ a ^ i = a ^ (i + d) := by
      rcases lt_or_gt_of_ne hmn with hlt | hlt
      · exact ⟨m, n - m, by omega, by simpa [Nat.add_sub_cancel' hlt.le] using h⟩
      · exact ⟨n, m - n, by omega, by simpa [Nat.add_sub_cancel' hlt.le] using h.symm⟩
    obtain ⟨i, d, hd, hid⟩ := key
    have per : ∀ k, i ≤ k → a ^ k = a ^ (k + d) := fun k hk => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [show i + j + d = j + (i + d) by ring, show i + j = j + i by ring, pow_add a j i,
        pow_add a j (i + d), hid]
    have per' : ∀ N k, i ≤ N → a ^ N = a ^ (N + d * k) := fun N k hN => by
      induction k with
      | zero => simp
      | succ k ih => rw [ih, mul_add, mul_one, ← add_assoc]; exact per _ (by omega)
    set N := d * (i + 1) with hN
    have hNi : i ≤ N := by nlinarith
    have hidem : (a ^ N) * (a ^ N) = a ^ N := by
      rw [← pow_add, show N + N = N + d * (i + 1) by rw [← hN]]
      exact (per' N (i + 1) hNi).symm
    have hidem' : ((a ^ N : C) : Matrix ι ι K) * ((a ^ N : C) : Matrix ι ι K) =
        ((a ^ N : C) : Matrix ι ι K) := by
      rw [← Subalgebra.coe_mul, hidem]
    by_cases h0 : ((a ^ N : C) : Matrix ι ι K) = 0
    · exfalso
      apply ha
      have := hC.2 (a : Matrix ι ι K) a.2 N (by simpa using h0)
      exact Subtype.ext this
    · by_cases h1 : ((a ^ N : C) : Matrix ι ι K) = 1
      · refine ⟨a ^ (N - 1), ?_⟩
        have hN1 : 1 ≤ N := by nlinarith
        rw [← pow_succ', Nat.sub_add_cancel hN1]
        exact Subtype.ext (by simpa using h1)
      · exact absurd ⟨_, (a ^ N).2, hidem', h0, h1⟩ hI

section Adjoint

variable {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}

/-- Adjoints with respect to a nondegenerate reflexive form are unique: if `B u (Y v) = B u (Y' v)`
for all `u, v` then `Y = Y'`. -/
theorem adj_unique (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {Y Y' : Matrix ι ι K} (h : ∀ u v, B u (Y *ᵥ v) = B u (Y' *ᵥ v)) : Y = Y' := by
  have h1 : ∀ v, Y *ᵥ v = Y' *ᵥ v := fun v => by
    have := hB.right_nondeg hnd (Y *ᵥ v - Y' *ᵥ v) (fun u => by rw [map_sub, h u v, sub_self])
    exact sub_eq_zero.1 this
  ext i j
  have := congrFun (h1 (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

variable (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
  {C : Subalgebra K (Matrix ι ι K)} (hS : IsStarStable B C)

/-- The adjoint of an element of a star-stable subalgebra. -/
noncomputable def adjC (x : C) : C := ⟨(hS x x.2).choose, (hS x x.2).choose_spec.1⟩

/-- Defining property of the adjoint: `B (x u) v = B u (adjC x v)` for `x ∈ C`. -/
theorem adjC_spec (x : C) (u v : ι → K) :
    B ((x : Matrix ι ι K) *ᵥ u) v = B u ((adjC hS x : Matrix ι ι K) *ᵥ v) :=
  (hS x x.2).choose_spec.2 u v

include hB hnd

/-- Characterisation of `adjC`: any matrix `Y` with `B (x u) v = B u (Y v)` for all `u, v` equals
`adjC x`. -/
theorem adjC_eq {x : C} {Y : Matrix ι ι K} (h : ∀ u v, B ((x : Matrix ι ι K) *ᵥ u) v = B u (Y *ᵥ v)) :
    (adjC hS x : Matrix ι ι K) = Y :=
  adj_unique hB hnd fun u v => by rw [← adjC_spec hS, h]

/-- The adjoint `adjC` is additive. -/
theorem adjC_add (x y : C) : adjC hS (x + y) = adjC hS x + adjC hS y :=
  Subtype.ext (adjC_eq hB hnd hS fun u v => by
    simp [Subalgebra.coe_add, Matrix.add_mulVec, Matrix.mulVec_add, adjC_spec hS])

/-- On a commutative (reduced) star-stable subalgebra the adjoint is multiplicative. -/
theorem adjC_mul (hC : IsRedComm C) (x y : C) : adjC hS (x * y) = adjC hS x * adjC hS y := by
  apply Subtype.ext
  have : (adjC hS (x * y) : Matrix ι ι K) = (adjC hS y : Matrix ι ι K) * (adjC hS x : Matrix ι ι K) :=
    adjC_eq hB hnd hS fun u v => by
      rw [Subalgebra.coe_mul, ← Matrix.mulVec_mulVec, adjC_spec hS x, adjC_spec hS y,
        Matrix.mulVec_mulVec]
  rw [this, Subalgebra.coe_mul]
  exact hC.1 _ (adjC hS y).2 _ (adjC hS x).2

/-- The adjoint is an involution: `adjC (adjC x) = x`. -/
theorem adjC_adjC (x : C) : adjC hS (adjC hS x) = x := by
  apply Subtype.ext
  apply adjC_eq hB hnd hS
  intro u v
  obtain ⟨ε, -, hrefl⟩ := hB.exists_eps
  have key : B ((adjC hS x : Matrix ι ι K) *ᵥ u) v = ε * σ (B v ((adjC hS x : Matrix ι ι K) *ᵥ u)) :=
    hrefl _ _
  rw [key, ← adjC_spec hS x v u, hrefl (x *ᵥ v) u]

/-- The adjoint involution of a star-stable commutative subalgebra, as a ring automorphism. -/
noncomputable def adjEquiv (hC : IsRedComm C) : C ≃+* C where
  toFun := adjC hS
  invFun := adjC hS
  left_inv := adjC_adjC hB hnd hS
  right_inv := adjC_adjC hB hnd hS
  map_mul' := adjC_mul hB hnd hS hC
  map_add' := adjC_add hB hnd hS

/-- The adjoint acts on scalars through `σ`: `adjC (c • 1) = σ c • 1`. -/
theorem adjC_algebraMap (c : K) : adjC hS (algebraMap K C c) = algebraMap K C (σ c) := by
  apply Subtype.ext
  apply adjC_eq hB hnd hS
  intro u v
  simp [Algebra.algebraMap_eq_smul_one, hB.sigma_sq, Matrix.smul_mulVec]

/-- The adjoint on `C` is the identity iff every element of `C` is self-adjoint for `B`. -/
theorem adjC_eq_self_iff :
    (∀ x : C, adjC hS x = x) ↔ ∀ X ∈ C, ∀ u v, B (X *ᵥ u) v = B u (X *ᵥ v) := by
  constructor
  · intro h X hX u v
    have := adjC_spec hS ⟨X, hX⟩ u v
    rw [h ⟨X, hX⟩] at this
    exact this
  · intro h x
    exact Subtype.ext (adjC_eq hB hnd hS fun u v => h x x.2 u v)

/-- Dichotomy for a nontrivial centre: either the adjoint is trivial and `B` is alternating, or it is
nontrivial and, for a scalar `ε` and some `θ ≠ 0` with `adjEquiv θ = ε θ`, `B v u = ε σ (B u v)`. -/
theorem adjC_kind [Nontrivial C] (hC : IsRedComm C) :
    ((∀ x, adjEquiv hB hnd hS hC x = x) ∧ ∀ u, B u u = 0) ∨
      ((∃ x, adjEquiv hB hnd hS hC x ≠ x) ∧ ∃ (ε : K) (θ : C), θ ≠ 0 ∧
        adjEquiv hB hnd hS hC θ = algebraMap K C ε * θ ∧ ∀ u v, B v u = ε * σ (B u v)) := by
  obtain ⟨ε, hε, hrefl⟩ := hB.exists_eps
  by_cases hid : ∀ x, adjEquiv hB hnd hS hC x = x
  · left
    refine ⟨hid, ?_⟩
    rcases hε with ⟨-, hne⟩ | ⟨-, -, hA⟩
    · exfalso
      apply hne
      ext c
      have h1 := adjC_algebraMap hB hnd hS c
      have h2 : adjC hS (algebraMap K C c) = algebraMap K C c := hid _
      rw [h2] at h1
      simpa using (algebraMap K C).injective h1.symm
    · exact hA
  · right
    refine ⟨not_forall.1 hid, ?_⟩
    rcases hε with ⟨rfl, -⟩ | ⟨rfl, hσ, -⟩
    · refine ⟨1, 1, one_ne_zero, ?_, hrefl⟩
      simp
    · obtain ⟨c, hc⟩ := not_forall.1 hid
      refine ⟨-1, c - adjEquiv hB hnd hS hC c, sub_ne_zero.2 (Ne.symm hc), ?_, hrefl⟩
      have := adjC_adjC hB hnd hS c
      show adjC hS (c - adjC hS c) = _
      have hsub : adjC hS (c - adjC hS c) = adjC hS c - adjC hS (adjC hS c) :=
        map_sub (adjEquiv hB hnd hS hC) c (adjC hS c)
      rw [hsub, this]
      have e : adjEquiv hB hnd hS hC c = adjC hS c := rfl
      rw [e]
      apply Subtype.ext
      simp [Algebra.algebraMap_eq_smul_one]

end Adjoint

section Conj

/-- General fact: two square matrices that agree on every vector (`A *ᵥ v = A' *ᵥ v`) are equal. -/
theorem mat_ext_mulVec {A A' : Matrix ι ι K} (h : ∀ v, A *ᵥ v = A' *ᵥ v) : A = A' := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

/-- The invertible matrix of a linear automorphism of `ι → K`. -/
noncomputable def glOfLinEquiv (g : (ι → K) ≃ₗ[K] (ι → K)) : GL ι K :=
  ⟨LinearMap.toMatrix' g.toLinearMap, LinearMap.toMatrix' g.symm.toLinearMap,
    by
      rw [← LinearMap.toMatrix'_comp]
      have : g.toLinearMap ∘ₗ g.symm.toLinearMap = LinearMap.id := LinearMap.ext fun v => by simp
      rw [this, LinearMap.toMatrix'_id],
    by
      rw [← LinearMap.toMatrix'_comp]
      have : g.symm.toLinearMap ∘ₗ g.toLinearMap = LinearMap.id := LinearMap.ext fun v => by simp
      rw [this, LinearMap.toMatrix'_id]⟩

/-- The matrix `glOfLinEquiv g` acts on vectors as the linear automorphism `g`. -/
theorem glOfLinEquiv_mulVec (g : (ι → K) ≃ₗ[K] (ι → K)) (v : ι → K) :
    (glOfLinEquiv g : Matrix ι ι K) *ᵥ v = g v := by
  simp [glOfLinEquiv, LinearMap.toMatrix'_mulVec]

/-- The `K`-algebra embedding of a subalgebra of matrices into `End_K (ι → K)`. -/
noncomputable def ctrRho (C : Subalgebra K (Matrix ι ι K)) : C →ₐ[K] Module.End K (ι → K) :=
  (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] _).toAlgHom.comp C.val

/-- The embedding `ctrRho C` sends `x ∈ C` to the endomorphism `v ↦ x *ᵥ v`. -/
theorem ctrRho_apply (C : Subalgebra K (Matrix ι ι K)) (x : C) (v : ι → K) :
    ctrRho C x v = (x : Matrix ι ι K) *ᵥ v := by
  simp [ctrRho, Matrix.toLinAlgEquiv'_apply]

end Conj

section Glue

variable {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}

/-- Two adjoint-stable field subalgebras of the same dimension and the same self-adjointness are
conjugate by an isometry. -/
theorem conj_of_field_data (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {C₁ C₂ : Subalgebra K (Matrix ι ι K)} (hR₁ : IsRedComm C₁) (hR₂ : IsRedComm C₂)
    (hF₁ : IsField C₁) (hF₂ : IsField C₂) (hS₁ : IsStarStable B C₁) (hS₂ : IsStarStable B C₂)
    (hd : Module.finrank K C₁ = Module.finrank K C₂)
    (hs : (∀ X ∈ C₁, ∀ u v, B (X *ᵥ u) v = B u (X *ᵥ v)) ↔
      (∀ X ∈ C₂, ∀ u v, B (X *ᵥ u) v = B u (X *ᵥ v))) :
    ∃ m : GL ι K, m ∈ isomGL B ∧ (C₂ : Set (Matrix ι ι K)) = conjSet m C₁ := by
  letI F₁ : Field C₁ := hF₁.toField
  letI F₂ : Field C₂ := hF₂.toField
  obtain ⟨g, hg, φ, hφ⟩ := exists_twist_conj_pair (E₁ := C₂) (E₂ := C₁) (B := B)
    (ctrRho C₂) (ctrRho C₁) (adjEquiv hB hnd hS₂ hR₂) (adjEquiv hB hnd hS₁ hR₁)
    (adjC_adjC hB hnd hS₂) (adjC_adjC hB hnd hS₁)
    (fun x v w => by
      rw [ctrRho_apply, ctrRho_apply]; exact adjC_spec hS₂ x v w)
    (fun x v w => by
      rw [ctrRho_apply, ctrRho_apply]; exact adjC_spec hS₁ x v w)
    (adjC_algebraMap hB hnd hS₂) hd.symm
    ((adjC_eq_self_iff hB hnd hS₂).trans (hs.symm.trans (adjC_eq_self_iff hB hnd hS₁).symm))
    (IsAltOrHerm.left_nondeg hnd) (hB.right_nondeg hnd) (adjC_kind hB hnd hS₂ hR₂)
  refine ⟨glOfLinEquiv g, fun u v => ?_, ?_⟩
  · rw [glOfLinEquiv_mulVec, glOfLinEquiv_mulVec]; exact hg u v
  · have hm : ∀ x : C₂, (glOfLinEquiv g : Matrix ι ι K) * ((φ x : C₁) : Matrix ι ι K) =
        (x : Matrix ι ι K) * (glOfLinEquiv g : Matrix ι ι K) := fun x => by
      apply mat_ext_mulVec
      intro v
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, glOfLinEquiv_mulVec,
        glOfLinEquiv_mulVec]
      have := hφ x v
      rw [ctrRho_apply, ctrRho_apply] at this
      exact this
    have hm' : ∀ x : C₂, (glOfLinEquiv g : Matrix ι ι K) * ((φ x : C₁) : Matrix ι ι K) *
        ((glOfLinEquiv g)⁻¹ : GL ι K) = (x : Matrix ι ι K) := fun x => by
      rw [hm x, mul_assoc, Units.mul_inv, mul_one]
    ext z
    constructor
    · intro hz
      exact ⟨_, (φ ⟨z, hz⟩).2, hm' ⟨z, hz⟩⟩
    · rintro ⟨y, hy, rfl⟩
      have := hm' (φ.symm ⟨y, hy⟩)
      rw [AlgEquiv.apply_symm_apply] at this
      have e : (glOfLinEquiv g : Matrix ι ι K) * y * ((glOfLinEquiv g)⁻¹ : GL ι K) =
          ((φ.symm ⟨y, hy⟩ : C₂) : Matrix ι ι K) := this
      show (glOfLinEquiv g : Matrix ι ι K) * y * ((glOfLinEquiv g)⁻¹ : GL ι K) ∈ C₂
      rw [e]
      exact (φ.symm ⟨y, hy⟩).2

/-- Two centres in `ctr2b (isomGL B)` of the same dimension and self-adjointness are conjugate under
`isomGL B`. -/
theorem ctr2b_conj (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {C₁ C₂ : Subalgebra K (Matrix ι ι K)} (h₁ : C₁ ∈ ctr2b (isomGL B))
    (h₂ : C₂ ∈ ctr2b (isomGL B)) (hd : Module.finrank K C₁ = Module.finrank K C₂)
    (hs : (∀ X ∈ C₁, ∀ u v, B (X *ᵥ u) v = B u (X *ᵥ v)) ↔
      (∀ X ∈ C₂, ∀ u v, B (X *ᵥ u) v = B u (X *ᵥ v))) :
    GConj (isomGL B) C₁ C₂ := by
  obtain ⟨H₁, hle₁, hss₁, hno₁, hns₁, rfl⟩ := h₁
  obtain ⟨H₂, hle₂, hss₂, hno₂, hns₂, rfl⟩ := h₂
  have hR₁ := commCenter_isRedComm hss₁
  have hR₂ := commCenter_isRedComm hss₂
  obtain ⟨m, hm, hm'⟩ := conj_of_field_data hB hnd hR₁ hR₂ (isField_of_noIdem hR₁ hno₁ hns₁)
    (isField_of_noIdem hR₂ hno₂ hns₂) (commCenter_isStarStable hB hnd hle₁)
    (commCenter_isStarStable hB hnd hle₂) hd hs
  exact ⟨m, hm, hm'⟩

end Glue

end NikolovSegal.MS.Forms
