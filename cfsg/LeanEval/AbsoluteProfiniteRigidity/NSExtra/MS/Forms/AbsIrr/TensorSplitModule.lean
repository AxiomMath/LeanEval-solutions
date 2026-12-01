module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.TensorSplitAux

/-! # `tensor_split_binary`: modules over a matrix algebra are tensor products

Part of the proof of `tensor_split_binary` (node 9, B3, of `BLUEPRINT-AbsIrr.md`).  If
`ρ : M_a(F) →ₐ[F] M_ι(F)` is an algebra homomorphism with `ι` nonempty, then `F^ι ≅ F^a ⊗ F^b`
for some `b`: in suitable coordinates `ρ m = m ⊗ 1` and every matrix commuting with `ρ(M_a(F))` has
the form `1 ⊗ y₀` (`exists_matrixPair`).  This is the matrix-level form of the classical fact that
every module over `M_a(F)` is a direct sum of copies of the simple module `F^a` (Wedderburn /
Morita), and the commutant of `M_a(F)` in `End(F^a ⊗ W)` is `1 ⊗ End(W)`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

/-- A module over `M_a(F)`: there are `b` and an invertible matrix pair `P, Q` with
`P (ρ m) Q = m ⊗ 1`, and every matrix commuting with `ρ(M_a)` becomes `1 ⊗ y₀`. -/
theorem exists_matrixPair [Nonempty ι] {a : ℕ}
    (ρ : Matrix (Fin a) (Fin a) F →ₐ[F] Matrix ι ι F) :
    ∃ (b : ℕ) (P : Matrix (Fin a × Fin b) ι F) (Q : Matrix ι (Fin a × Fin b) F),
      P * Q = 1 ∧ Q * P = 1 ∧
      (∀ m, P * ρ m * Q = m ⊗ₖ (1 : Matrix (Fin b) (Fin b) F)) ∧
      (∀ y : Matrix ι ι F, (∀ m, y * ρ m = ρ m * y) →
        ∃ y₀ : Matrix (Fin b) (Fin b) F, P * y * Q = (1 : Matrix (Fin a) (Fin a) F) ⊗ₖ y₀) := by
  classical
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · exfalso
      obtain ⟨v⟩ := ‹Nonempty ι›
      have h0 : (1 : Matrix (Fin 0) (Fin 0) F) = 0 := Subsingleton.elim _ _
      have h1 := congrArg (fun A => ρ A v v) h0
      simp at h1
    · exact h
  set o : Fin a := ⟨0, ha⟩ with ho
  set E : Fin a → Fin a → Matrix ι ι F := fun i j => ρ (Matrix.single i j 1) with hE
  have hEE : ∀ i j k l, E i j * E k l = if j = k then E i l else 0 := by
    intro i j k l
    simp only [hE, ← map_mul]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  have hsum : ∑ i, E i i = 1 := by
    simp only [hE, ← map_sum]; rw [Matrix.sum_single_one, map_one]
  have hmulE : ∀ (m : Matrix (Fin a) (Fin a) F) j, ρ m * E j o = ∑ p, m p j • E p o := by
    intro m j
    simp only [hE, ← map_mul, ← map_smul, ← map_sum]
    congr 1
    ext x y
    by_cases h : o = y <;> simp [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, h]
  let W : Submodule F (ι → F) := LinearMap.range (Matrix.toLin' (E o o))
  have hW : ∀ i u, E o i *ᵥ u ∈ W := by
    intro i u
    refine ⟨E o i *ᵥ u, ?_⟩
    simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hEE]
  have hWfix : ∀ z ∈ W, E o o *ᵥ z = z := by
    rintro z ⟨v, rfl⟩
    simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hEE]
  let w := Module.finBasis F W
  have hvec : ∀ z ∈ W, ∀ i j, E o i *ᵥ (E j o *ᵥ z) = if i = j then z else 0 := by
    intro z hz i j
    rw [Matrix.mulVec_mulVec, hEE]
    by_cases h : i = j
    · subst h; simp [hWfix z hz]
    · simp [h]
  have hterm : ∀ (m : Matrix (Fin a) (Fin a) F) z, z ∈ W → ∀ i j,
      E o i *ᵥ (ρ m *ᵥ (E j o *ᵥ z)) = m i j • z := by
    intro m z hz i j
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, hmulE, Finset.mul_sum]
    simp only [mul_smul_comm, hEE]
    simp [Matrix.sum_mulVec, Matrix.smul_mulVec, hWfix z hz]
  let g : Fin a → (ι → F) →ₗ[F] W := fun i => (Matrix.toLin' (E o i)).codRestrict W (hW i)
  have hg : ∀ i u, ((g i u : W) : ι → F) = E o i *ᵥ u := fun i u => rfl
  let Pl : (ι → F) →ₗ[F] (Fin a × Fin (Module.finrank F W) → F) :=
    LinearMap.pi fun p => (w.coord p.2) ∘ₗ g p.1
  let Ql : (Fin a × Fin (Module.finrank F W) → F) →ₗ[F] (ι → F) :=
    Fintype.linearCombination F (fun p => E p.1 o *ᵥ (w p.2 : ι → F))
  have hPl : ∀ u i l, Pl u (i, l) = w.repr (g i u) l := fun u i l => rfl
  have hQl : ∀ x, Ql x = ∑ p, x p • (E p.1 o *ᵥ (w p.2 : ι → F)) := fun x => by
    simp [Ql, Fintype.linearCombination_apply]
  have hwW : ∀ k, (w k : ι → F) ∈ W := fun k => (w k).2
  -- g i of Ql x
  have hgQ : ∀ x i, g i (Ql x) = ∑ k, x (i, k) • w k := by
    intro x i
    apply Subtype.ext
    simp only [hg, hQl, Matrix.mulVec_sum, Matrix.mulVec_smul, hvec _ (hwW _),
      Fintype.sum_prod_type, Submodule.coe_sum, Submodule.coe_smul]
    simp
  have hA : ∀ x, Pl (Ql x) = x := by
    intro x
    ext ⟨i, l⟩
    rw [hPl, hgQ]
    simp [map_sum, Finsupp.single_apply]
  have hB : ∀ u, Ql (Pl u) = u := by
    intro u
    have h1 : ∀ i, ∑ l, w.repr (g i u) l • (w l : ι → F) = E o i *ᵥ u := by
      intro i
      rw [← hg]
      have e := congrArg (Subtype.val : W → ι → F) (w.sum_repr (g i u))
      simp only [Submodule.coe_sum, Submodule.coe_smul] at e
      exact e
    rw [hQl, Fintype.sum_prod_type]
    calc _ = ∑ i, E i o *ᵥ (∑ l, w.repr (g i u) l • (w l : ι → F)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [hPl, Matrix.mulVec_sum, Matrix.mulVec_smul]
      _ = ∑ i, E i i *ᵥ u := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h1, Matrix.mulVec_mulVec, hEE]; simp
      _ = u := by rw [← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
  have key : ∀ {r c : Type} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
      (A B : Matrix r c F), (∀ x, A *ᵥ x = B *ᵥ x) → A = B := by
    intro r c _ _ _ _ A B h
    exact Matrix.toLin'.injective (LinearMap.ext fun x => by simpa [Matrix.toLin'_apply] using h x)
  have hkron : ∀ {b : ℕ} (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) x i l,
      ((A ⊗ₖ B) *ᵥ x) (i, l) = ∑ j, ∑ k, A i j * B l k * x (j, k) := by
    intro b A B x i l
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  have hP : ∀ z, (LinearMap.toMatrix' Pl) *ᵥ z = Pl z := fun z => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have hQ : ∀ z, (LinearMap.toMatrix' Ql) *ᵥ z = Ql z := fun z => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  refine ⟨Module.finrank F W, LinearMap.toMatrix' Pl, LinearMap.toMatrix' Ql, ?_, ?_, ?_, ?_⟩
  · apply key; intro x
    rw [← Matrix.mulVec_mulVec, hQ, hP, hA, Matrix.one_mulVec]
  · apply key; intro x
    rw [← Matrix.mulVec_mulVec, hP, hQ, hB, Matrix.one_mulVec]
  · intro m
    apply key; intro x
    simp only [← Matrix.mulVec_mulVec, hP, hQ]
    funext ⟨i, l⟩
    have : g i (ρ m *ᵥ Ql x) = ∑ j, ∑ k, (x (j, k) * m i j) • w k := by
      apply Subtype.ext
      simp only [hg, hQl, Matrix.mulVec_sum, Matrix.mulVec_smul, hterm _ _ (hwW _),
        Fintype.sum_prod_type, Submodule.coe_sum, Submodule.coe_smul]
      simp [smul_smul]
    rw [hPl, this, hkron]
    simp [map_sum, Finsupp.single_apply, mul_comm, Matrix.one_apply, mul_ite, Finset.sum_ite_eq]
  · intro y hy
    have hyE : ∀ i j, y * E i j = E i j * y := fun i j => hy _
    have hyW : ∀ k, y *ᵥ (w k : ι → F) ∈ W := by
      intro k
      have := hWfix _ (hwW k)
      have h2 : y *ᵥ (w k : ι → F) = E o o *ᵥ (y *ᵥ (w k : ι → F)) := by
        rw [Matrix.mulVec_mulVec, ← hyE, ← Matrix.mulVec_mulVec, this]
      rw [h2]; exact hW o _
    refine ⟨Matrix.of fun l k => w.repr ⟨_, hyW k⟩ l, ?_⟩
    apply key; intro x
    simp only [← Matrix.mulVec_mulVec, hP, hQ]
    funext ⟨i, l⟩
    have h2 : ∀ j k, E o i *ᵥ (y *ᵥ (E j o *ᵥ (w k : ι → F)))
        = if i = j then y *ᵥ (w k : ι → F) else 0 := by
      intro j k
      rw [Matrix.mulVec_mulVec _ y (E j o), hyE, ← Matrix.mulVec_mulVec _ (E j o) y,
        hvec _ (hyW k)]
    have : g i (y *ᵥ Ql x) = ∑ k, x (i, k) • (⟨_, hyW k⟩ : W) := by
      apply Subtype.ext
      simp only [hg, hQl, Matrix.mulVec_sum, Matrix.mulVec_smul, Fintype.sum_prod_type,
        Submodule.coe_sum, Submodule.coe_smul, h2]
      simp [ite_smul, Finset.sum_ite_eq]
    rw [hPl, this, hkron, map_sum]
    simp only [map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.one_apply]
    simp [mul_comm, ite_mul, Finset.sum_ite_eq]

end NikolovSegal.MS.Forms.AbsIrr
