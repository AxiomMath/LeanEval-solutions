module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.TensorSplitAux
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.TensorSplitModule
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.TensorSplitAlg

/-! # `tensor_split`: the binary lemma (B3)

Node 9 (B3) of `BLUEPRINT-AbsIrr.md`: the `F`-rational form of the tensor decomposition of
Kleidman–Liebeck §4.4 / Aschbacher (1984) §5.  If `A, B ≤ GL ι F` commute and `A ⊔ B` is absolutely
irreducible (`SpanTop`), then `F^ι ≅ F^a ⊗ F^b` with `A = A₀ ⊗ 1`, `B = 1 ⊗ B₀`, and `A₀`, `B₀`
absolutely irreducible.  The proof combines the structure of the centraliser of `B`
(`TensorSplitAlg.lean`: it is `M_a(F)`) with the module structure
`F^ι ≅ F^a ⊗ F^b` (`TensorSplitModule.lean`), and then transports spanning properties along the
tensor splitting (`spanTop_of_split`) using the slice maps `piL`, `piR`.

## Main results

* `tensor_split_binary` : the binary tensor splitting.
* `spanTop_of_split` : both tensor factors of a spanning commuting pair span.
* `exists_gl_left`, `exists_gl_right` : an invertible matrix of the form `m ⊗ 1` (resp. `1 ⊗ m`)
  comes from an invertible `m`.
* `mem_sup_of_commute` : in `GL`, `A ⊔ B = A B` when `A` and `B` commute elementwise.
* `kron_one_inj`, `one_kron_inj`, `piL`, `piR`, `eq_top_of_single_mem` : matrix lemmas.

## References

* Kleidman–Liebeck, *The subgroup structure of the finite classical groups*, §4.4.
* Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76 (1984), §5.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]


section Helpers

variable {a b : ℕ}

/-- General group theory: if two subgroups `A`, `B` of a group commute elementwise, every element of `A ⊔ B` is a product `x * y` with `x ∈ A`, `y ∈ B`. -/
theorem mem_sup_of_commute (A B : Subgroup (GL ι F)) (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    {g : GL ι F} (hg : g ∈ A ⊔ B) : ∃ x ∈ A, ∃ y ∈ B, g = x * y := by
  let S : Subgroup (GL ι F) :=
    { carrier := {g | ∃ x ∈ A, ∃ y ∈ B, g = x * y}
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨x, hx, y, hy, rfl⟩ ⟨x', hx', y', hy', rfl⟩
        refine ⟨x * x', A.mul_mem hx hx', y * y', B.mul_mem hy hy', ?_⟩
        calc x * y * (x' * y') = x * (y * x') * y' := by simp only [mul_assoc]
          _ = x * (x' * y) * y' := by rw [hc x' hx' y hy]
          _ = x * x' * (y * y') := by simp only [mul_assoc]
      inv_mem' := by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        refine ⟨x⁻¹, A.inv_mem hx, y⁻¹, B.inv_mem hy, ?_⟩
        calc (x * y)⁻¹ = (y * x)⁻¹ := by rw [hc x hx y hy]
          _ = x⁻¹ * y⁻¹ := mul_inv_rev y x }
  have hle : A ⊔ B ≤ S := sup_le (fun x hx => ⟨x, hx, 1, B.one_mem, (mul_one x).symm⟩)
    (fun y hy => ⟨1, A.one_mem, y, hy, (one_mul y).symm⟩)
  exact hle hg

/-- The map `M ↦ M ⊗ₖ 1` on square matrices is injective when the second factor has positive size. -/
theorem kron_one_inj (hb : 0 < b) {M N : Matrix (Fin a) (Fin a) F}
    (h : M ⊗ₖ (1 : Matrix (Fin b) (Fin b) F) = N ⊗ₖ 1) : M = N := by
  ext i j
  have := congrFun (congrFun h (i, ⟨0, hb⟩)) (j, ⟨0, hb⟩)
  simpa [Matrix.kroneckerMap_apply] using this

/-- The map `M ↦ 1 ⊗ₖ M` on square matrices is injective when the first factor has positive size. -/
theorem one_kron_inj (ha : 0 < a) {M N : Matrix (Fin b) (Fin b) F}
    (h : (1 : Matrix (Fin a) (Fin a) F) ⊗ₖ M = (1 : Matrix (Fin a) (Fin a) F) ⊗ₖ N) : M = N := by
  ext i j
  have := congrFun (congrFun h (⟨0, ha⟩, i)) (⟨0, ha⟩, j)
  simpa [Matrix.kroneckerMap_apply] using this

/-- Conjugation by a left-invertible pair is multiplicative: if `Q * P = 1` then `P (X Y) Q = (P X Q) (P Y Q)`. -/
theorem pq_conj {κ : Type} [Fintype κ] (P : Matrix κ ι F) (Q : Matrix ι κ F) (h2 : Q * P = 1)
    (X Y : Matrix ι ι F) : P * (X * Y) * Q = (P * X * Q) * (P * Y * Q) := by
  have : (P * X * Q) * (P * Y * Q) = P * X * (Q * P) * Y * Q := by simp only [Matrix.mul_assoc]
  rw [this, h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

variable {P : Matrix (Fin a × Fin b) ι F} {Q : Matrix ι (Fin a × Fin b) F}

/-- If `x z = 1` and `P x Q = m ⊗ 1`, `P z Q = m' ⊗ 1` (with `P, Q` mutually inverse), then `m m' = 1`. -/
theorem left_mul_eq_one (h1 : P * Q = 1) (h2 : Q * P = 1) (hb : 0 < b) (x z : Matrix ι ι F)
    (hxz : x * z = 1) (m m' : Matrix (Fin a) (Fin a) F)
    (hm : P * x * Q = m ⊗ₖ 1) (hm' : P * z * Q = m' ⊗ₖ 1) : m * m' = 1 := by
  apply kron_one_inj hb
  calc (m * m') ⊗ₖ (1 : Matrix (Fin b) (Fin b) F) = (m ⊗ₖ 1) * (m' ⊗ₖ 1) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = P * (x * z) * Q := by rw [← hm, ← hm', pq_conj P Q h2]
    _ = 1 ⊗ₖ 1 := by rw [hxz, Matrix.mul_one, h1, Matrix.one_kronecker_one]

/-- If `x z = 1` and `P x Q = 1 ⊗ m`, `P z Q = 1 ⊗ m'` (with `P, Q` mutually inverse), then `m m' = 1`. -/
theorem right_mul_eq_one (h1 : P * Q = 1) (h2 : Q * P = 1) (ha : 0 < a) (x z : Matrix ι ι F)
    (hxz : x * z = 1) (m m' : Matrix (Fin b) (Fin b) F)
    (hm : P * x * Q = (1 : Matrix (Fin a) (Fin a) F) ⊗ₖ m)
    (hm' : P * z * Q = (1 : Matrix (Fin a) (Fin a) F) ⊗ₖ m') : m * m' = 1 := by
  apply one_kron_inj ha
  calc (1 : Matrix (Fin a) (Fin a) F) ⊗ₖ (m * m') = (1 ⊗ₖ m) * (1 ⊗ₖ m') := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = P * (x * z) * Q := by rw [← hm, ← hm', pq_conj P Q h2]
    _ = 1 ⊗ₖ 1 := by rw [hxz, Matrix.mul_one, h1, Matrix.one_kronecker_one]

/-- If `x : GL ι F` and `x⁻¹` both have the form `m ⊗ 1` (resp. `m' ⊗ 1`) after conjugation by `P, Q`, then `x` is the image of a unit `y` of `GL_a(F)` under `y ↦ y ⊗ 1`. -/
theorem exists_gl_left (h1 : P * Q = 1) (h2 : Q * P = 1) (hb : 0 < b) (x : GL ι F)
    (m m' : Matrix (Fin a) (Fin a) F)
    (hm : P * (x : Matrix ι ι F) * Q = m ⊗ₖ 1)
    (hm' : P * ((x⁻¹ : GL ι F) : Matrix ι ι F) * Q = m' ⊗ₖ 1) :
    ∃ y : GL (Fin a) F, simHom P Q h1 h2 (kronLeft (Fin a) (Fin b) F y) = x := by
  refine ⟨⟨m, m', left_mul_eq_one h1 h2 hb _ _ (by simp) m m' hm hm',
    left_mul_eq_one h1 h2 hb _ _ (by simp) m' m hm' hm⟩, ?_⟩
  apply Units.ext
  show Q * (m ⊗ₖ (1 : Matrix (Fin b) (Fin b) F)) * P = (x : Matrix ι ι F)
  rw [← hm]
  calc Q * (P * (x : Matrix ι ι F) * Q) * P = (Q * P) * (x : Matrix ι ι F) * (Q * P) := by
        simp only [Matrix.mul_assoc]
    _ = (x : Matrix ι ι F) := by rw [h2, Matrix.one_mul, Matrix.mul_one]

/-- If `x : GL ι F` and `x⁻¹` both have the form `1 ⊗ m` (resp. `1 ⊗ m'`) after conjugation by `P, Q`, then `x` is the image of a unit `y` of `GL_b(F)` under `y ↦ 1 ⊗ y`. -/
theorem exists_gl_right (h1 : P * Q = 1) (h2 : Q * P = 1) (ha : 0 < a) (x : GL ι F)
    (m m' : Matrix (Fin b) (Fin b) F)
    (hm : P * (x : Matrix ι ι F) * Q = (1 : Matrix (Fin a) (Fin a) F) ⊗ₖ m)
    (hm' : P * ((x⁻¹ : GL ι F) : Matrix ι ι F) * Q = (1 : Matrix (Fin a) (Fin a) F) ⊗ₖ m') :
    ∃ y : GL (Fin b) F, simHom P Q h1 h2 (kronRight (Fin a) (Fin b) F y) = x := by
  refine ⟨⟨m, m', right_mul_eq_one h1 h2 ha _ _ (by simp) m m' hm hm',
    right_mul_eq_one h1 h2 ha _ _ (by simp) m' m hm' hm⟩, ?_⟩
  apply Units.ext
  show Q * ((1 : Matrix (Fin a) (Fin a) F) ⊗ₖ m) * P = (x : Matrix ι ι F)
  rw [← hm]
  calc Q * (P * (x : Matrix ι ι F) * Q) * P = (Q * P) * (x : Matrix ι ι F) * (Q * P) := by
        simp only [Matrix.mul_assoc]
    _ = (x : Matrix ι ι F) := by rw [h2, Matrix.one_mul, Matrix.mul_one]

end Helpers

section Span

variable {a b : ℕ}

/-- General linear algebra: a subspace of `Matrix n n F` containing all matrix units `single i j 1` is the whole space. -/
theorem eq_top_of_single_mem {n : Type} [Fintype n] [DecidableEq n]
    (S : Submodule F (Matrix n n F)) (h : ∀ i j, Matrix.single i j (1 : F) ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro X _
  rw [Matrix.matrix_eq_sum_single X]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  have := S.smul_mem (X i j) (h i j)
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at this

/-- Left slice: `X ↦ (X_{(i,l₀),(j,l₀)})_{ij}`. -/
def piL (l0 : Fin b) :
    Matrix (Fin a × Fin b) (Fin a × Fin b) F →ₗ[F] Matrix (Fin a) (Fin a) F where
  toFun X := Matrix.of fun i j => X (i, l0) (j, l0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Right slice: `X ↦ (X_{(k₀,i),(k₀,j)})_{ij}`. -/
def piR (k0 : Fin a) :
    Matrix (Fin a × Fin b) (Fin a × Fin b) F →ₗ[F] Matrix (Fin b) (Fin b) F where
  toFun X := Matrix.of fun i j => X (k0, i) (k0, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The left slice of a Kronecker product: `piL l₀ (u ⊗ v) = v l₀ l₀ • u`. -/
theorem piL_kron (l0 : Fin b) (u : Matrix (Fin a) (Fin a) F) (v : Matrix (Fin b) (Fin b) F) :
    piL l0 (u ⊗ₖ v) = v l0 l0 • u := by
  ext i j
  show (u ⊗ₖ v) (i, l0) (j, l0) = _
  simp [Matrix.kroneckerMap_apply, mul_comm]

/-- The right slice of a Kronecker product: `piR k₀ (u ⊗ v) = u k₀ k₀ • v`. -/
theorem piR_kron (k0 : Fin a) (u : Matrix (Fin a) (Fin a) F) (v : Matrix (Fin b) (Fin b) F) :
    piR k0 (u ⊗ₖ v) = u k0 k0 • v := by
  ext i j
  show (u ⊗ₖ v) (k0, i) (k0, j) = _
  simp [Matrix.kroneckerMap_apply]

/-- If `P * Q = 1` then `P (Q X P) Q = X`. -/
theorem pxq {κ : Type} [Fintype κ] [DecidableEq κ] (P : Matrix κ ι F) (Q : Matrix ι κ F) (h1 : P * Q = 1)
    (X : Matrix κ κ F) : P * (Q * X * P) * Q = X := by
  calc P * (Q * X * P) * Q = (P * Q) * X * (P * Q) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- Splitting of a spanning pair of commuting subgroups: both factors span. -/
theorem spanTop_of_split [Nonempty ι] (P : Matrix (Fin a × Fin b) ι F)
    (Q : Matrix ι (Fin a × Fin b) F) (h1 : P * Q = 1) (h2 : Q * P = 1)
    (A B : Subgroup (GL ι F)) (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) (hspan : SpanTop (A ⊔ B))
    (A₀ : Subgroup (GL (Fin a) F)) (B₀ : Subgroup (GL (Fin b) F))
    (hA : A = (A₀.map (kronLeft (Fin a) (Fin b) F)).map (simHom P Q h1 h2))
    (hB : B = (B₀.map (kronRight (Fin a) (Fin b) F)).map (simHom P Q h1 h2)) :
    SpanTop A₀ ∧ SpanTop B₀ := by
  have hne : Nonempty (Fin a × Fin b) := nonempty_of_left_inv h2
  obtain ⟨⟨k0⟩, ⟨l0⟩⟩ : Nonempty (Fin a) ∧ Nonempty (Fin b) := by
    rcases hne with ⟨k, l⟩; exact ⟨⟨k⟩, ⟨l⟩⟩
  have hxA : ∀ x ∈ A, ∃ u ∈ A₀, ((x : GL ι F) : Matrix ι ι F) =
      Q * ((u : GL (Fin a) F).val ⊗ₖ (1 : Matrix (Fin b) (Fin b) F)) * P := by
    intro x hx
    rw [hA] at hx
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.1 hx
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 hz
    exact ⟨u, hu, rfl⟩
  have hyB : ∀ y ∈ B, ∃ v ∈ B₀, ((y : GL ι F) : Matrix ι ι F) =
      Q * ((1 : Matrix (Fin a) (Fin a) F) ⊗ₖ (v : GL (Fin b) F).val) * P := by
    intro y hy
    rw [hB] at hy
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.1 hy
    obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.1 hz
    exact ⟨v, hv, rfl⟩
  have hprod : ∀ x ∈ A, ∀ y ∈ B, ∃ u ∈ A₀, ∃ v ∈ B₀,
      P * (((x * y : GL ι F) : GL ι F) : Matrix ι ι F) * Q =
        (u : GL (Fin a) F).val ⊗ₖ (v : GL (Fin b) F).val := by
    intro x hx y hy
    obtain ⟨u, hu, hxu⟩ := hxA x hx
    obtain ⟨v, hv, hyv⟩ := hyB y hy
    refine ⟨u, hu, v, hv, ?_⟩
    rw [Units.val_mul, pq_conj P Q h2, hxu, hyv, pxq P Q h1, pxq P Q h1,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hAspan : ∀ z ∈ Submodule.span F
      (Set.range fun h : (A ⊔ B : Subgroup (GL ι F)) => ((h : GL ι F) : Matrix ι ι F)),
      piL l0 (P * z * Q) ∈ Submodule.span F
        (Set.range fun h : A₀ => ((h : GL (Fin a) F) : Matrix (Fin a) (Fin a) F)) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨g, hg⟩, rfl⟩ := hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup_of_commute A B hc hg
      obtain ⟨u, hu, v, hv, h⟩ := hprod x hx y hy
      show piL l0 (P * (((x * y : GL ι F) : GL ι F) : Matrix ι ι F) * Q) ∈ _
      rw [h, piL_kron]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩)
    | zero => simp
    | add z w _ _ hz hw =>
      rw [Matrix.mul_add, Matrix.add_mul, map_add]; exact Submodule.add_mem _ hz hw
    | smul c z _ hz =>
      rw [Matrix.mul_smul, Matrix.smul_mul, map_smul]; exact Submodule.smul_mem _ _ hz
  have hBspan : ∀ z ∈ Submodule.span F
      (Set.range fun h : (A ⊔ B : Subgroup (GL ι F)) => ((h : GL ι F) : Matrix ι ι F)),
      piR k0 (P * z * Q) ∈ Submodule.span F
        (Set.range fun h : B₀ => ((h : GL (Fin b) F) : Matrix (Fin b) (Fin b) F)) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨g, hg⟩, rfl⟩ := hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup_of_commute A B hc hg
      obtain ⟨u, hu, v, hv, h⟩ := hprod x hx y hy
      show piR k0 (P * (((x * y : GL ι F) : GL ι F) : Matrix ι ι F) * Q) ∈ _
      rw [h, piR_kron]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩)
    | zero => simp
    | add z w _ _ hz hw =>
      rw [Matrix.mul_add, Matrix.add_mul, map_add]; exact Submodule.add_mem _ hz hw
    | smul c z _ hz =>
      rw [Matrix.mul_smul, Matrix.smul_mul, map_smul]; exact Submodule.smul_mem _ _ hz
  have htop : ∀ X : Matrix ι ι F, X ∈ Submodule.span F
      (Set.range fun h : (A ⊔ B : Subgroup (GL ι F)) => ((h : GL ι F) : Matrix ι ι F)) := by
    intro X
    have := hspan
    unfold SpanTop at this
    rw [this]; trivial
  constructor
  · apply eq_top_of_single_mem
    intro i j
    have := hAspan _ (htop (Q * (Matrix.single i j (1 : F) ⊗ₖ (1 : Matrix (Fin b) (Fin b) F)) * P))
    rwa [pxq P Q h1, piL_kron, Matrix.one_apply_eq, one_smul] at this
  · apply eq_top_of_single_mem
    intro i j
    have := hBspan _ (htop (Q * ((1 : Matrix (Fin a) (Fin a) F) ⊗ₖ Matrix.single i j (1 : F)) * P))
    rwa [pxq P Q h1, piR_kron, Matrix.one_apply_eq, one_smul] at this

/-- General group theory: if `H ≤ f.range` for a homomorphism `f`, then `f (f⁻¹ H) = H`. -/
theorem eq_of_le_range {G G' : Type*} [Group G] [Group G'] (f : G →* G') (H : Subgroup G')
    (h : H ≤ f.range) : (H.comap f).map f = H := by
  rw [Subgroup.map_comap_eq, inf_of_le_right h]

end Span

/-- **Binary tensor splitting (B3; Kleidman–Liebeck 4.4, F-rational form).**  Commuting subgroups
`A, B ≤ GL ι F` with `A ⊔ B` absolutely irreducible: `F^ι ≅ F^a ⊗ F^b` with `A = A₀ ⊗ 1`,
`B = 1 ⊗ B₀`, `A₀`, `B₀` absolutely irreducible.  Proof: `𝒜 = span A`, `ℬ = span B` commute and
`𝒜ℬ = M_n`; `rad 𝒜` generates a nilpotent ideal of `M_n`, so is `0`; `Z(𝒜)` is central in `M_n`,
so `= F`; so `𝒜` is central simple over the finite field `F`, hence `≅ M_a(F)`
(`Scheme2cAlg.matrix_structure_of_central_simple`), `F^ι ≅ F^a ⊗ W`, `ℬ ⊆ 1 ⊗ M_b`. -/
theorem tensor_split_binary [Finite F] [Nonempty ι] (A B : Subgroup (GL ι F))
    (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) (hspan : SpanTop (A ⊔ B)) :
    ∃ (a b : ℕ) (A₀ : Subgroup (GL (Fin a) F)) (B₀ : Subgroup (GL (Fin b) F))
      (P : Matrix (Fin a × Fin b) ι F) (Q : Matrix ι (Fin a × Fin b) F)
      (h1 : P * Q = 1) (h2 : Q * P = 1),
      SpanTop A₀ ∧ SpanTop B₀ ∧
      A = (A₀.map (kronLeft (Fin a) (Fin b) F)).map (simHom P Q h1 h2) ∧
      B = (B₀.map (kronRight (Fin a) (Fin b) F)).map (simHom P Q h1 h2) := by
  classical
  obtain ⟨a, ρ, hA, hB⟩ := exists_commutant_matrix A B hc hspan
  obtain ⟨b, P, Q, h1, h2, hρ, hy⟩ := exists_matrixPair ρ
  have hne : Nonempty (Fin a × Fin b) := nonempty_of_left_inv h2
  obtain ⟨⟨k0⟩, ⟨l0⟩⟩ : Nonempty (Fin a) ∧ Nonempty (Fin b) := by
    rcases hne with ⟨k, l⟩; exact ⟨⟨k⟩, ⟨l⟩⟩
  have ha : 0 < a := Fin.pos k0
  have hb : 0 < b := Fin.pos l0
  have hAf : A ≤ ((simHom P Q h1 h2).comp (kronLeft (Fin a) (Fin b) F)).range := by
    intro x hx
    obtain ⟨m, hm⟩ := hA x hx
    obtain ⟨m', hm'⟩ := hA x⁻¹ (A.inv_mem hx)
    obtain ⟨y, hy⟩ := exists_gl_left h1 h2 hb x m m' (by rw [← hm]; exact hρ m)
      (by rw [← hm']; exact hρ m')
    exact ⟨y, hy⟩
  have hBg : B ≤ ((simHom P Q h1 h2).comp (kronRight (Fin a) (Fin b) F)).range := by
    intro x hx
    obtain ⟨m, hm⟩ := hy (x : Matrix ι ι F) (fun m => (hB m x hx).symm)
    obtain ⟨m', hm'⟩ := hy ((x⁻¹ : GL ι F) : Matrix ι ι F) (fun m => (hB m x⁻¹ (B.inv_mem hx)).symm)
    obtain ⟨y, hy⟩ := exists_gl_right h1 h2 ha x m m' hm hm'
    exact ⟨y, hy⟩
  have eA : A = ((A.comap ((simHom P Q h1 h2).comp (kronLeft (Fin a) (Fin b) F))).map
      (kronLeft (Fin a) (Fin b) F)).map (simHom P Q h1 h2) := by
    rw [Subgroup.map_map]; exact (eq_of_le_range _ _ hAf).symm
  have eB : B = ((B.comap ((simHom P Q h1 h2).comp (kronRight (Fin a) (Fin b) F))).map
      (kronRight (Fin a) (Fin b) F)).map (simHom P Q h1 h2) := by
    rw [Subgroup.map_map]; exact (eq_of_le_range _ _ hBg).symm
  obtain ⟨s1, s2⟩ := spanTop_of_split P Q h1 h2 A B hc hspan _ _ eA eB
  exact ⟨a, b, _, _, P, Q, h1, h2, s1, s2, eA, eB⟩

end NikolovSegal.MS.Forms.AbsIrr
