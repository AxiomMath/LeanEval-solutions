module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.UUnipotent

/-!
# The abelian family `Z ≅ K^m` in `PSU_{2m+2+ε}(K)` and its Levi action
-/

@[expose] public section

namespace RandomGeneration

open Matrix

section Sigma

variable (K : Type) [Field K] [Fintype K]

/-- For `|K| = q ^ 2`, the Frobenius `x ↦ x ^ q` is an involutive ring endomorphism. -/
theorem exists_sigma (q : ℕ) (hq : Fintype.card K = q ^ 2) :
    ∃ σ : K →+* K, (∀ x, σ x = x ^ q) ∧ ∀ x, σ (σ x) = x := by
  obtain ⟨d, hp, hd⟩ := FiniteField.card K (ringChar K)
  haveI : Fact (ringChar K).Prime := ⟨hp⟩
  have hdvd : q ∣ (ringChar K) ^ (d : ℕ) := by
    rw [← hd, hq]; exact Dvd.intro_left _ (pow_two q).symm
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  refine ⟨iterateFrobenius K (ringChar K) f, fun x => ?_, fun x => ?_⟩
  · rw [iterateFrobenius_def, hf]
  · rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← hf, ← pow_two, ← hq,
      FiniteField.pow_card]

end Sigma

section Hm

variable {K : Type} [Field K] (σ : K →+* K) (m : ℕ)

/-- The column vector attached to `w`. -/
def colm (w : Fin m → K) : Matrix (Fin m) Unit K := Matrix.of fun i _ => w i

/-- The skew-hermitian matrix supported on the first row and column. -/
def Hm (w : Fin m → K) : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) K :=
  Matrix.fromBlocks 0 (-adj σ (colm m w)) (colm m w) 0

variable {σ m}

theorem adj_Hm (hσ : ∀ x, σ (σ x) = x) (w : Fin m → K) : adj σ (Hm σ m w) = -Hm σ m w := by
  simp [Hm, adj_fromBlocks, adj_neg, adj_adj hσ, adj_zero, Matrix.fromBlocks_neg]

theorem Hm_add (w w' : Fin m → K) : Hm σ m (w + w') = Hm σ m w + Hm σ m w' := by
  have : colm m (w + w') = colm m w + colm m w' := by ext i j; simp [colm]
  simp only [Hm, this, adj_add, Matrix.fromBlocks_add]
  simp [neg_add]
  exact add_comm _ _

theorem Hm_zero : Hm σ m (0 : Fin m → K) = 0 := by
  have : colm m (0 : Fin m → K) = 0 := by ext i j; simp [colm]
  simp [Hm, this, adj_zero]

theorem Hm_injective : Function.Injective (Hm σ m : (Fin m → K) → _) := by
  intro w w' h
  funext i
  have := congrFun (congrFun h (Sum.inr i)) (Sum.inl ())
  simpa [Hm, colm, Matrix.fromBlocks] using this

/-- `w ↦ Hm w` as an additive homomorphism. -/
def HmHom : (Fin m → K) →+ Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) K where
  toFun := Hm σ m
  map_zero' := Hm_zero
  map_add' := Hm_add

/-- Block diagonal matrix `diag(α, D)`. -/
def blkMat (α : K) (D : Matrix (Fin m) (Fin m) K) : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) K :=
  Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => α) 0 0 D

theorem blkMat_mul (α α' : K) (D D' : Matrix (Fin m) (Fin m) K) :
    blkMat α D * blkMat α' D' = blkMat (α * α') (D * D') := by
  simp only [blkMat, Matrix.fromBlocks_multiply]
  simp
  ext i j; simp [Matrix.mul_apply]

theorem blkMat_one : blkMat (1 : K) (1 : Matrix (Fin m) (Fin m) K) = 1 := by
  simp only [blkMat]
  rw [← Matrix.fromBlocks_one]
  congr 1

/-- `diag(α, D)` as a unit. -/
def blk (α : Kˣ) (D : GL (Fin m) K) : GL (Unit ⊕ Fin m) K :=
  ⟨blkMat (α : K) (D : Matrix (Fin m) (Fin m) K),
    blkMat ((α⁻¹ : Kˣ) : K) ((D⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K),
    by rw [blkMat_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, mul_inv_cancel,
      Units.val_one, Units.val_one, blkMat_one],
    by rw [blkMat_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, inv_mul_cancel,
      Units.val_one, Units.val_one, blkMat_one]⟩

theorem det_blk (α : Kˣ) (D : GL (Fin m) K) :
    ((blk α D : GL (Unit ⊕ Fin m) K) : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) K).det = α * (D : Matrix (Fin m) (Fin m) K).det := by
  simp [blk, blkMat, Matrix.det_fromBlocks_zero₂₁]

theorem blk_conj_Hm (hσ : ∀ x, σ (σ x) = x) (α : Kˣ) (D : GL (Fin m) K) (w : Fin m → K) :
    ((blk α D : GL (Unit ⊕ Fin m) K) : Matrix _ _ K) * Hm σ m w *
        adj σ ((blk α D : GL (Unit ⊕ Fin m) K) : Matrix _ _ K) =
      Hm σ m ((σ α) • (D : Matrix (Fin m) (Fin m) K) *ᵥ w) := by
  have h1 : (D : Matrix (Fin m) (Fin m) K) * colm m w *
      adj σ (Matrix.of fun (_ _ : Unit) => (α : K)) = colm m ((σ α) • (D : Matrix _ _ K) *ᵥ w) := by
    ext i j
    simp [colm, adj, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_comm]
  have h2 : (Matrix.of fun (_ _ : Unit) => (α : K)) * -adj σ (colm m w) *
      adj σ (D : Matrix (Fin m) (Fin m) K) = -adj σ (colm m ((σ α) • (D : Matrix _ _ K) *ᵥ w)) := by
    rw [← h1, adj_mul, adj_mul, adj_adj hσ]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  simp only [Hm, blk, blkMat, adj_fromBlocks, adj_zero, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [h1, h2]

end Hm

section Count

variable {K : Type} [Field K] [Fintype K] (σ : K →+* K) (m : ℕ)

/-- Number of nonzero squares. -/
theorem card_units_le_two_mul_card_sq [DecidableEq K] :
    Fintype.card K - 1 ≤ 2 * (Finset.univ.image (fun β : Kˣ => (β : K) ^ 2)).card := by
  have h1 : Fintype.card Kˣ ≤ 2 * (Finset.univ.image (fun β : Kˣ => (β : K) ^ 2)).card := by
    refine Finset.card_le_mul_card_image Finset.univ 2 ?_
    intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    refine (Finset.card_le_card (t := {a, -a}) ?_).trans Finset.card_le_two
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have : (b : K) = a ∨ (b : K) = -a := sq_eq_sq_iff_eq_or_eq_neg.mp hb
    rcases this with h2 | h2
    · simp [Units.ext h2]
    · have : b = -a := Units.ext (by simpa using h2)
      simp [this]
  rwa [Fintype.card_units] at h1

/-- The matrices `σ(α) • D` with `σ(α det D) = α det D`. -/
def MU : Set (Matrix (Fin m) (Fin m) K) :=
  {T | ∃ (α : Kˣ) (D : GL (Fin m) K),
    σ ((α : K) * (D : Matrix (Fin m) (Fin m) K).det) = (α : K) * (D : Matrix (Fin m) (Fin m) K).det ∧
      T = σ α • (D : Matrix (Fin m) (Fin m) K)}

variable {σ m}

/-- Reachability: the vector `t` with `t j = c₀ j * β ^ 2` is `c₀ ᵥ* T` for some `T ∈ MU`. -/
theorem mem_orbit_MU (hσ : ∀ x, σ (σ x) = x) (c₀ : Fin m → K) (j : Fin m) (hj : c₀ j ≠ 0)
    (β : Kˣ) (t : Fin m → K) (htj : t j = c₀ j * (β : K) ^ 2) :
    t ∈ {c | ∃ T ∈ MU σ m, c = c₀ ᵥ* T} := by
  classical
  set cv : Fin m → K := fun i => if i = j then (β : K) else (t i / β - c₀ i) / c₀ j with hcv
  set Dm : Matrix (Fin m) (Fin m) K := Matrix.updateRow 1 j cv with hDm
  have hdet : Dm.det = β := by
    have := Matrix.det_updateRow_sum (1 : Matrix (Fin m) (Fin m) K) j cv
    have h2 : (∑ k, cv k • (1 : Matrix (Fin m) (Fin m) K) k) = cv := by
      ext i
      simp [Matrix.one_apply, Finset.sum_apply]
    rw [h2] at this
    simpa [hcv] using this
  have hβ : (β : K) ≠ 0 := β.ne_zero
  have hD : IsUnit Dm := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact β.isUnit
  set D : GL (Fin m) K := hD.unit with hDdef
  have hσβ : σ (β : K) ≠ 0 := by
    intro h; apply hβ; simpa [hσ] using congrArg σ h
  refine ⟨σ (σ β) • Dm, ⟨Units.mk0 (σ (β : K)) hσβ, D, ?_, ?_⟩, ?_⟩
  · simp only [Units.val_mk0, hDdef, IsUnit.unit_spec, hdet, map_mul, hσ]
    exact mul_comm _ _
  · simp [hDdef, hσ]
  · funext i
    simp only [hσ, Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul, hDm,
      Matrix.updateRow_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [if_true, hcv, htj]; ring
      · intro x _ hx; simp [hx, Matrix.one_apply_ne hx]
      · simp
    · rw [Finset.sum_eq_add j i (Ne.symm hij)]
      · simp only [if_true, hcv, hij, if_false, Matrix.one_apply_eq, Ne.symm hij]
        field_simp
        ring
      · intro x _ hx
        simp [hx.1, Matrix.one_apply, hx.2]
      · simp
      · simp

/-- **Orbit count** for the family `MU`: every nonzero `c₀` has at least
`((|K| - 1) / 2) * |K| ^ (m - 1)` images `c₀ ᵥ* T`, `T ∈ MU`. -/
theorem orbit_count_MU (hσ : ∀ x, σ (σ x) = x) (hm : 1 ≤ m) (c₀ : Fin m → K) (hc₀ : c₀ ≠ 0) :
    (Fintype.card K - 1) / 2 * Fintype.card K ^ (m - 1) ≤
      {c | ∃ T ∈ MU σ m, c = c₀ ᵥ* T}.ncard := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, c₀ j ≠ 0 := by
    by_contra h
    exact hc₀ (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
  set sqF : Finset K := Finset.univ.image (fun β : Kˣ => (β : K) ^ 2) with hsqF
  let F : sqF × ({i : Fin m // i ≠ j} → K) → (Fin m → K) := fun p i =>
    if h : i = j then c₀ j * (p.1 : K) else p.2 ⟨i, h⟩
  have hF : Function.Injective F := by
    rintro ⟨s, u⟩ ⟨s', u'⟩ h
    have h1 : s = s' := by
      have := congrFun h j
      simp only [F, dif_pos] at this
      exact Subtype.ext (mul_left_cancel₀ hj this)
    subst h1
    congr 1
    funext i
    have := congrFun h i
    simpa [F, i.2] using this
  have hsub : Set.range F ⊆ {c | ∃ T ∈ MU σ m, c = c₀ ᵥ* T} := by
    rintro _ ⟨⟨s, u⟩, rfl⟩
    obtain ⟨β, hβ⟩ := Finset.mem_image.mp s.2
    refine mem_orbit_MU hσ c₀ j hj β _ ?_
    simp [F, hβ.2]
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_range_of_injective hF] at h1
  have h2 : Nat.card (sqF × ({i : Fin m // i ≠ j} → K)) =
      sqF.card * Fintype.card K ^ (m - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [h2] at h1
  have h3 : Fintype.card K - 1 ≤ 2 * sqF.card := card_units_le_two_mul_card_sq (K := K)
  refine le_trans ?_ h1
  exact Nat.mul_le_mul_right _ (by omega)

end Count

end RandomGeneration
