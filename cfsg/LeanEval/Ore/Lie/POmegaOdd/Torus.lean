module

public import LeanEval.Ore.Lie.POmegaOdd.Frame
public import LeanEval.Ore.Lie.POmegaOdd.Triangular
public import LeanEval.Ore.Lie.POmegaOdd.Regular

/-!
# The split torus, the unipotent radicals and regularity for `Ω_{2n+1}`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

/-- Index type `e₁..eₙ, z, fₙ..f₁` of the standard basis of the `(2n+1)`-dimensional orthogonal space. -/
abbrev Ix (n : ℕ) := Fin n ⊕ Fin n ⊕ Unit

/-- Position of the basis vector in the flag `e₁ < … < eₙ < z < fₙ < … < f₁`. -/
@[expose] def posOdd (n : ℕ) : Ix n → ℤ
  | .inl i => i
  | .inr (.inr ()) => n
  | .inr (.inl i) => 2 * n - i

theorem posOdd_injective (n : ℕ) : Function.Injective (posOdd n) := by
  rintro (i | i | ⟨⟩) (j | j | ⟨⟩) h <;> simp only [posOdd] at h <;> first | omega | simp_all <;> omega

variable {n : ℕ} {K : Type} [Field K]

/-- Diagonal weights `(t₁,…,tₙ, t₁⁻¹,…,tₙ⁻¹, 1)`. -/
@[expose] def wOdd (t : Fin n → Kˣ) : Ix n → K
  | .inl i => (t i : K)
  | .inr (.inl i) => ((t i)⁻¹ : Kˣ)
  | .inr (.inr ()) => 1

/-- The torus element as an element of `GL`. -/
@[expose] def hOdd (t : Fin n → Kˣ) : GL (Ix n) K :=
  ⟨diagonal (wOdd t), diagonal (fun a => (wOdd t a)⁻¹), by
    ext a b
    by_cases hab : a = b
    · subst hab
      rcases a with i | i | ⟨⟩ <;> simp [wOdd]
    · simp [Matrix.diagonal_apply, hab, Matrix.mul_apply, Matrix.one_apply], by
    ext a b
    by_cases hab : a = b
    · subst hab
      rcases a with i | i | ⟨⟩ <;> simp [wOdd]
    · simp [Matrix.diagonal_apply, hab, Matrix.mul_apply, Matrix.one_apply]⟩

theorem hOdd_val (t : Fin n → Kˣ) : ((hOdd t : GL (Ix n) K) : Matrix (Ix n) (Ix n) K) =
    diagonal (wOdd t) := rfl

theorem hOdd_inv_val (t : Fin n → Kˣ) : (((hOdd t)⁻¹ : GL (Ix n) K) : Matrix (Ix n) (Ix n) K) =
    diagonal (fun a => (wOdd t a)⁻¹) := rfl

theorem wOdd_ne_zero (t : Fin n → Kˣ) (a : Ix n) : wOdd t a ≠ 0 := by
  rcases a with i | i | ⟨⟩ <;> simp [wOdd]

theorem hOdd_conj_apply (t : Fin n → Kˣ) (y : GL (Ix n) K) (a b : Ix n) :
    ((hOdd t * y * (hOdd t)⁻¹ : GL (Ix n) K) : Matrix (Ix n) (Ix n) K) a b =
      wOdd t a * (y : Matrix (Ix n) (Ix n) K) a b * (wOdd t b)⁻¹ := by
  rw [Units.val_mul, Units.val_mul, hOdd_val, hOdd_inv_val, Matrix.mul_diagonal,
    Matrix.diagonal_mul]

theorem hOdd_mem_iso (t : Fin n → Kˣ) : hOdd t ∈ IsoGrp (StatedQuadOdd n K) := by
  rw [mem_isoGrp]
  intro v
  simp only [StatedQuadOdd, hOdd_val, Matrix.mulVec_diagonal]
  simp only [wOdd, Units.val_inv_eq_inv_val]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have := (t i).ne_zero
    field_simp
  · simp

theorem conj_mem_ut (t : Fin n → Kˣ) [Finite K] (p : Ix n → ℤ) (hp : Function.Injective p)
    {y : GL (Ix n) K} (hy : y ∈ utGrp p hp) :
    hOdd t * y * (hOdd t)⁻¹ ∈ utGrp p hp := by
  obtain ⟨h1, h0⟩ := (mem_utGrp _ _ _).1 hy
  refine (mem_utGrp _ _ _).2 ?_
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · rw [hOdd_conj_apply, h1 a]; have := wOdd_ne_zero t a; field_simp
  · rw [hOdd_conj_apply, h0 a b hab]; simp

theorem comm_diag_eq_one (t : Fin n → Kˣ) (hw : Function.Injective (wOdd t)) [Finite K]
    (p : Ix n → ℤ) (hp : Function.Injective p)
    {c : GL (Ix n) K} (hc : c ∈ utGrp p hp)
    (hcomm : c * hOdd t = hOdd t * c) : c = 1 := by
  obtain ⟨h1, h0⟩ := (mem_utGrp _ _ _).1 hc
  ext a b
  have e := congrArg (fun m : GL (Ix n) K => (m : Matrix (Ix n) (Ix n) K) a b) hcomm
  simp only [Units.val_mul, hOdd_val, Matrix.mul_diagonal, Matrix.diagonal_mul] at e
  by_cases hab : a = b
  · subst hab; simp [h1 a]
  · have hne : wOdd t a ≠ wOdd t b := fun h => hab (hw h)
    have : (c : Matrix (Ix n) (Ix n) K) a b = 0 := by
      have : ((c : Matrix (Ix n) (Ix n) K) a b) * (wOdd t b - wOdd t a) = 0 := by
        linear_combination e
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd (sub_eq_zero.1 h).symm hne
    simp [this, Matrix.one_apply, hab]

/-- Unipotent radical (or its opposite, for `p = -posOdd`) inside the isometry group. -/
@[expose] def unipOdd [Finite K] (p : Ix n → ℤ) (hp : Function.Injective p) :
    Subgroup (GL (Ix n) K) := utGrp p hp ⊓ IsoGrp (StatedQuadOdd n K)

theorem unipOdd_normalised [Finite K] (t : Fin n → Kˣ) (p : Ix n → ℤ) (hp : Function.Injective p)
    {y : GL (Ix n) K} (hy : y ∈ unipOdd p hp) : hOdd t * y * (hOdd t)⁻¹ ∈ unipOdd p hp :=
  ⟨conj_mem_ut t p hp hy.1,
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (hOdd_mem_iso t) hy.2)
      (Subgroup.inv_mem _ (hOdd_mem_iso t))⟩

theorem regular_unip_left [Finite K] (t : Fin n → Kˣ) (hw : Function.Injective (wOdd t))
    (p : Ix n → ℤ) (hp : Function.Injective p) :
    ∀ u ∈ unipOdd (K := K) p hp, ∃ x ∈ unipOdd (K := K) p hp, u = x⁻¹ * hOdd t * x * (hOdd t)⁻¹ := by
  haveI : Finite (GL (Ix n) K) := by
    haveI := Fintype.ofFinite K
    infer_instance
  exact regular_left_surj _ (hOdd t) (fun y hy => unipOdd_normalised t p hp hy)
    (fun c hc hcomm => comm_diag_eq_one t hw p hp hc.1 hcomm)

theorem regular_unip_right [Finite K] (t : Fin n → Kˣ) (hw : Function.Injective (wOdd t))
    (p : Ix n → ℤ) (hp : Function.Injective p) :
    ∀ v ∈ unipOdd (K := K) p hp, ∃ z ∈ unipOdd (K := K) p hp, v = hOdd t * z * (hOdd t)⁻¹ * z⁻¹ := by
  haveI : Finite (GL (Ix n) K) := by
    haveI := Fintype.ofFinite K
    infer_instance
  exact regular_right_surj _ (hOdd t) (fun y hy => unipOdd_normalised t p hp hy)
    (fun c hc hcomm => comm_diag_eq_one t hw p hp hc.1 hcomm)

end CFSG.LeanEval.Ore
