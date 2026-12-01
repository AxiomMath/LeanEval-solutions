module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.Basic

/-!
# Node `lf-A1b`: middle block embedding and transfer of diagonal automorphisms

`midEmbed m K : SL m K →* SL (m+2) K`, `x ↦ diag(1, x, 1)`.  `U₊(m)` maps onto `Umid (m+2)`,
and `Uplus (m+2) = Umid * Vgrp`.  *Transfer*: an arbitrary diagonal automorphism `η` of the middle
block is induced by an *inner* automorphism of `SL_{m+2}` composed with the standard
`slStd (m+2) K t σ ε` (the entries `1, n` of the torus fix the determinant; `diag(t,1,…,1)` acts
trivially on the middle block).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open CFSG.ComponentClassification


/-! ### The block-diagonal embedding on matrices -/

/-- The middle index `i ↦ i + 1`. -/
def mi {m : ℕ} (i : Fin m) : Fin (m + 2) := i.castSucc.succ

@[simp] theorem mi_val {m : ℕ} (i : Fin m) : (mi i).val = i.val + 1 := by simp [mi]

theorem mi_injective {m : ℕ} : Function.Injective (mi : Fin m → Fin (m + 2)) := by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega

theorem fin_cases3 {m : ℕ} (a : Fin (m + 2)) : a = 0 ∨ a = Fin.last (m + 1) ∨ ∃ i, a = mi i := by
  rcases a with ⟨a, ha⟩
  by_cases h0 : a = 0
  · left; exact Fin.ext h0
  by_cases h1 : a = m + 1
  · right; left; exact Fin.ext h1
  right; right; exact ⟨⟨a - 1, by omega⟩, Fin.ext (by simp; omega)⟩

@[simp] theorem mi_ne_zero {m : ℕ} (i : Fin m) : mi i ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

@[simp] theorem mi_ne_last {m : ℕ} (i : Fin m) : mi i ≠ Fin.last (m + 1) := by
  intro h; have := congrArg Fin.val h; simp at this; omega

@[simp] theorem zero_ne_last {m : ℕ} : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
  intro h; have := congrArg Fin.val h; simp at this

@[simp] theorem zero_ne_mi {m : ℕ} (i : Fin m) : (0 : Fin (m + 2)) ≠ mi i := (mi_ne_zero i).symm

@[simp] theorem last_ne_mi {m : ℕ} (i : Fin m) : Fin.last (m + 1) ≠ mi i := (mi_ne_last i).symm

@[simp] theorem last_ne_zero' {m : ℕ} : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := zero_ne_last.symm

@[simp] theorem mi_inj {m : ℕ} (i j : Fin m) : mi i = mi j ↔ i = j := mi_injective.eq_iff

theorem sum_fin3 {m : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (m + 2) → M) :
    ∑ c, f c = f 0 + ∑ i : Fin m, f (mi i) + f (Fin.last (m + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [mi, add_assoc]

variable {m : ℕ} {K : Type} [Field K]

/-- `diag(1, A, 1)` for an arbitrary matrix `A`. -/
def midM (A : Matrix (Fin m) (Fin m) K) : Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
  Matrix.of fun a b =>
    if h : 0 < a.val ∧ a.val < m + 1 ∧ 0 < b.val ∧ b.val < m + 1 then
      A ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
    else if a = b then 1 else 0

@[simp] theorem midM_mi_mi (A : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    midM A (mi i) (mi j) = A i j := by
  simp only [midM, Matrix.of_apply, mi_val]
  rw [dif_pos (by have := i.isLt; have := j.isLt; omega)]
  simp

@[simp] theorem midM_zero_right (A : Matrix (Fin m) (Fin m) K) (a : Fin (m + 2)) :
    midM A a 0 = if a = 0 then 1 else 0 := by
  simp [midM]

@[simp] theorem midM_zero_left (A : Matrix (Fin m) (Fin m) K) (b : Fin (m + 2)) :
    midM A 0 b = if 0 = b then 1 else 0 := by
  simp [midM]

@[simp] theorem midM_last_right (A : Matrix (Fin m) (Fin m) K) (a : Fin (m + 2)) :
    midM A a (Fin.last (m + 1)) = if a = Fin.last (m + 1) then 1 else 0 := by
  simp [midM]

@[simp] theorem midM_last_left (A : Matrix (Fin m) (Fin m) K) (b : Fin (m + 2)) :
    midM A (Fin.last (m + 1)) b = if Fin.last (m + 1) = b then 1 else 0 := by
  simp [midM]

theorem midM_mul (A B : Matrix (Fin m) (Fin m) K) : midM (A * B) = midM A * midM B := by
  ext a b
  rw [Matrix.mul_apply, sum_fin3]
  rcases fin_cases3 a with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases fin_cases3 b with rfl | rfl | ⟨j, rfl⟩ <;>
    simp [Matrix.mul_apply]

theorem midM_one : midM (1 : Matrix (Fin m) (Fin m) K) = 1 := by
  ext a b
  rcases fin_cases3 a with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases fin_cases3 b with rfl | rfl | ⟨j, rfl⟩ <;>
    simp [Matrix.one_apply]


theorem det_midM (A : Matrix (Fin m) (Fin m) K) : (midM A).det = A.det := by
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · rw [Fin.succAbove_zero]
    rw [Matrix.det_succ_column _ (Fin.last m)]
    rw [Finset.sum_eq_single (Fin.last m)]
    · rw [Fin.succAbove_last]
      have : ((midM A).submatrix Fin.succ Fin.succ).submatrix (Fin.castSucc : Fin m → Fin (m + 1))
          (Fin.castSucc : Fin m → Fin (m + 1)) = A := by
        ext i j; exact midM_mi_mi A i j
      rw [this]
      have h1 : (midM A) (Fin.last m).succ (Fin.last m).succ = 1 := by
        rw [Fin.succ_last]; simp
      simp [h1, ← two_mul, pow_mul]
    · intro i _ hi
      have : i.succ ≠ Fin.last (m + 1) := by
        intro h; apply hi; rw [← Fin.succ_last] at h; exact Fin.succ_injective _ h
      simp [Matrix.submatrix, this]
    · simp
  · intro b _ hb
    simp [hb]
  · simp

@[expose] noncomputable def midEmbed (m : ℕ) (K : Type) [Field K] : SL m K →* SL (m + 2) K where
  toFun x := ⟨midM (x : Matrix (Fin m) (Fin m) K), by rw [det_midM, x.2]⟩
  map_one' := Subtype.ext (by
    show midM ((1 : SL m K) : Matrix (Fin m) (Fin m) K) = 1
    rw [Matrix.SpecialLinearGroup.coe_one]; exact midM_one)
  map_mul' x y := Subtype.ext (by
    show midM ((x * y : SL m K) : Matrix (Fin m) (Fin m) K) = midM (x : Matrix (Fin m) (Fin m) K) *
        midM (y : Matrix (Fin m) (Fin m) K)
    rw [Matrix.SpecialLinearGroup.coe_mul]; exact midM_mul _ _)

theorem coe_midEmbed (x : SL m K) :
    ((midEmbed m K x : SL (m + 2) K) : Matrix (Fin (m + 2)) (Fin (m + 2)) K) =
      midM (x : Matrix (Fin m) (Fin m) K) := rfl

theorem midEmbed_injective (m : ℕ) (K : Type) [Field K] : Function.Injective (midEmbed m K) := by
  intro x y h
  apply Subtype.ext; ext i j
  have := congrFun (congrFun (congrArg Subtype.val h) (mi i)) (mi j)
  simpa [coe_midEmbed] using this

theorem midM_transpose (A : Matrix (Fin m) (Fin m) K) : midM A.transpose = (midM A).transpose := by
  ext a b
  rcases fin_cases3 a with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases fin_cases3 b with rfl | rfl | ⟨j, rfl⟩ <;>
    simp [eq_comm]

theorem midM_map (σ : K →+* K) (A : Matrix (Fin m) (Fin m) K) : midM (A.map σ) = (midM A).map σ :=
    by
  ext a b
  rcases fin_cases3 a with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases fin_cases3 b with rfl | rfl | ⟨j, rfl⟩ <;>
    simp [apply_ite σ]

/-- `diag(d, 1, …, 1)`. -/
def dd (m : ℕ) (d : K) : Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
  Matrix.diagonal fun i => if i = 0 then d else 1

theorem dd_comm_midM (d : K) (A : Matrix (Fin m) (Fin m) K) : dd m d * midM A = midM A * dd m d :=
    by
  ext a b
  rcases fin_cases3 a with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases fin_cases3 b with rfl | rfl | ⟨j, rfl⟩ <;>
    simp [dd, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem det_dd (d : K) : (dd m d).det = d := by
  simp [dd, Matrix.det_diagonal]

theorem mem_Uplus' {n : ℕ} {g : SL n K} :
    g ∈ Uplus n K ↔ ∀ i j : Fin n, ¬ (i.val + 1 ≤ j.val) →
      (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j := Iff.rfl

theorem mem_Umid' {n : ℕ} {g : SL n K} :
    g ∈ Umid n K ↔ ∀ i j : Fin n, ¬ (0 < i.val ∧ i.val < j.val ∧ j.val + 1 < n) →
      (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j := Iff.rfl

theorem mem_Vgrp' {n : ℕ} {g : SL n K} :
    g ∈ Vgrp n K ↔ ∀ i j : Fin n, ¬ (i.val < j.val ∧ (i.val = 0 ∨ j.val + 1 = n)) →
      (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j := Iff.rfl

theorem Umid_le_Uplus (n : ℕ) (K : Type) [Field K] : Umid n K ≤ Uplus n K := by
  intro g hg
  rw [mem_Umid'] at hg
  rw [mem_Uplus']
  intro i j h
  exact hg i j (by omega)

theorem Vgrp_le_Uplus (n : ℕ) (K : Type) [Field K] : Vgrp n K ≤ Uplus n K := by
  intro g hg
  rw [mem_Vgrp'] at hg
  rw [mem_Uplus']
  intro i j h
  exact hg i j (by omega)

theorem exists_restrict (g : SL (m + 2) K)
    (hg : ∀ a b : Fin (m + 2), ¬ (a.val + 1 ≤ b.val) →
      (g : Matrix (Fin (m + 2)) (Fin (m + 2)) K) a b =
          (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) K) a b) :
    ∃ y : SL m K, y ∈ Uplus m K ∧ ∀ i j, (y : Matrix (Fin m) (Fin m) K) i j =
      (g : Matrix (Fin (m + 2)) (Fin (m + 2)) K) (mi i) (mi j) := by
  have hdet : (Matrix.of fun i j : Fin m => (g : Matrix (Fin (m + 2)) (Fin (m + 2)) K) (mi i) (mi
      j)).det = 1 := by
    rw [Matrix.det_of_upperTriangular]
    · apply Finset.prod_eq_one
      intro i _
      simp only [Matrix.of_apply]
      rw [hg _ _ (by simp)]; simp
    · intro i j hij
      simp only [id] at hij
      simp only [Matrix.of_apply]
      rw [hg _ _ (by simp; omega)]
      simp [Matrix.one_apply, ne_of_gt hij]
  refine ⟨⟨_, hdet⟩, mem_Uplus'.2 ?_, fun i j => rfl⟩
  intro i j hij
  show (g : Matrix (Fin (m + 2)) (Fin (m + 2)) K) (mi i) (mi j) = _
  rw [hg _ _ (by simp; omega)]
  simp [Matrix.one_apply]

theorem Umid_edge (m : ℕ) (hh : SL (m + 2) K) (h : hh ∈ Umid (m + 2) K) (a b : Fin (m + 2))
    (hab : a = 0 ∨ b = 0 ∨ a = Fin.last (m + 1) ∨ b = Fin.last (m + 1)) :
    (hh : Matrix (Fin (m + 2)) (Fin (m + 2)) K) a b =
        (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) K) a b := by
  rw [mem_Umid'] at h
  apply h
  rcases hab with rfl | rfl | rfl | rfl <;> simp [Fin.val_last] <;> omega

theorem midEmbed_Uplus (m : ℕ) (K : Type) [Field K] :
    (Uplus m K).map (midEmbed m K) = Umid (m + 2) K := by
  ext h
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_Uplus'] at hy
    rw [mem_Umid']
    intro a b hP
    rw [coe_midEmbed]
    rcases fin_cases3 a with rfl | rfl | ⟨i, rfl⟩ <;>
        rcases fin_cases3 b with rfl | rfl | ⟨j, rfl⟩ <;>
      first
      | (simp [Matrix.one_apply]; done)
      | skip
    have hij : ¬ (i.val + 1 ≤ j.val) := by
      intro h1; apply hP; have := j.isLt; simp; omega
    simp [hy i j hij, Matrix.one_apply]
  · intro hh
    obtain ⟨y, hy, hyv⟩ := exists_restrict h (fun a b hab => by
      have := Umid_le_Uplus _ _ hh
      rw [mem_Uplus'] at this
      exact this a b hab)
    refine ⟨y, ?_, ?_⟩
    · rw [mem_Uplus'] at hy ⊢
      exact hy
    · apply Subtype.ext; ext a b
      rw [coe_midEmbed]
      rcases fin_cases3 a with rfl | rfl | ⟨i, rfl⟩ <;>
          rcases fin_cases3 b with rfl | rfl | ⟨j, rfl⟩ <;>
        first
        | (rw [Umid_edge m h hh _ _ (by simp)]; simp [Matrix.one_apply]; done)
        | (simp [hyv])

theorem Uplus_eq_mul_two (m : ℕ) (g : SL (m + 2) K) (hgU : g ∈ Uplus (m + 2) K) :
    ∃ u ∈ Umid (m + 2) K, ∃ v ∈ Vgrp (m + 2) K, g = u * v := by
  have hg := mem_Uplus'.1 hgU
  obtain ⟨y, hy, hyv⟩ := exists_restrict g hg
  have hu : midEmbed m K y ∈ Umid (m + 2) K := by
    rw [← midEmbed_Uplus]; exact Subgroup.mem_map_of_mem _ hy
  refine ⟨midEmbed m K y, hu, (midEmbed m K y)⁻¹ * g, ?_, by simp⟩
  refine mem_Vgrp'.2 ?_
  intro a b hP
  have hv : (((midEmbed m K y)⁻¹ * g : SL (m + 2) K) : Matrix (Fin (m + 2)) (Fin (m + 2)) K) =
      midM ((y⁻¹ : SL m K) : Matrix (Fin m) (Fin m) K) *
          (g : Matrix (Fin (m + 2)) (Fin (m + 2)) K) := by
    rw [← map_inv, Matrix.SpecialLinearGroup.coe_mul, coe_midEmbed]
  rw [hv, Matrix.mul_apply, sum_fin3]
  have hyy : ∀ i j, ∑ k, ((y⁻¹ : SL m K) : Matrix (Fin m) (Fin m) K) i k *
      (g : Matrix (Fin (m + 2)) (Fin (m + 2)) K) (mi k) (mi j) =
          (1 : Matrix (Fin m) (Fin m) K) i j := by
    intro i j
    have := congrFun (congrFun (congrArg Subtype.val (inv_mul_cancel y)) i) j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply] at this
    simpa [hyv] using this
  rcases fin_cases3 a with rfl | rfl | ⟨i, rfl⟩
  · have hb : b = 0 := by
      rcases fin_cases3 b with rfl | rfl | ⟨j, rfl⟩
      · rfl
      · exact absurd ⟨by simp, Or.inl rfl⟩ hP
      · exact absurd ⟨by simp, Or.inl rfl⟩ hP
    subst hb
    simp [hg 0 0 (by simp)]
  · simp only [midM_last_left, midM_zero_right, midM_mi_mi]
    simp [hg _ _ (by simp [Fin.val_last]; omega : ¬ ((Fin.last (m + 1)).val + 1 ≤ b.val))]
  · rcases fin_cases3 b with rfl | rfl | ⟨j, rfl⟩
    · simp [fun k => hg (mi k) 0 (by simp)]
    · exact absurd ⟨by simp [Fin.val_last] <;> omega, Or.inr (by simp)⟩ hP
    · simp only [midM_zero_right, midM_last_right, midM_mi_mi, mi_ne_zero, mi_ne_last, if_false,
        zero_mul, zero_add, add_zero, hyy i j]
      simp [Matrix.one_apply]

theorem Uplus_eq_mul (n : ℕ) (K : Type) [Field K] : ∀ g ∈ Uplus n K,
    ∃ u ∈ Umid n K, ∃ v ∈ Vgrp n K, g = u * v := by
  intro g hg
  match n, g, hg with
  | m + 2, g, hg => exact Uplus_eq_mul_two m g hg
  | 0, g, _ => exact ⟨1, one_mem _, 1, one_mem _, Subsingleton.elim _ _⟩
  | 1, g, hg =>
    refine ⟨1, one_mem _, 1, one_mem _, ?_⟩
    have := mem_Uplus'.1 hg 0 0 (by simp)
    apply Subtype.ext; ext a b
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    simpa using this

theorem slFld_entry {n : ℕ} (σ : K ≃+* K) (g : SL n K) (i j : Fin n) :
    ((slFld σ g : SL n K) : Matrix (Fin n) (Fin n) K) i j = σ (g i j) := rfl

theorem slDual_matrix {n : ℕ} (g : SL n K) :
    ((slDual n K g : SL n K) : Matrix (Fin n) (Fin n) K) =
        ((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K).transpose := rfl

theorem midEmbed_fld (σ : K ≃+* K) (x : SL m K) :
    midEmbed m K (slFld σ x) = slFld σ (midEmbed m K x) := by
  apply Subtype.ext; ext a b
  rw [coe_midEmbed, slFld_entry, coe_midEmbed]
  rcases fin_cases3 a with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases fin_cases3 b with rfl | rfl | ⟨j, rfl⟩ <;>
    simp [slFld_entry, apply_ite σ]

theorem midEmbed_dual (x : SL m K) :
    midEmbed m K (slDual m K x) = slDual (m + 2) K (midEmbed m K x) := by
  apply Subtype.ext
  rw [slDual_matrix (midEmbed m K x), ← map_inv (midEmbed m K), coe_midEmbed, coe_midEmbed,
    slDual_matrix, ← midM_transpose]

/-- The element of `SL_{m+2}` acting on the middle block as `A ∈ GL_m`. -/
@[expose] noncomputable def cMid (A : GL (Fin m) K) : SL (m + 2) K :=
  ⟨midM A.val * dd m ((A.det⁻¹ : Kˣ) : K), by
    rw [Matrix.det_mul, det_midM, det_dd, ← Matrix.GeneralLinearGroup.val_det_apply, ←
        Units.val_mul,
      mul_inv_cancel]; rfl⟩

theorem conj_cMid (A : GL (Fin m) K) (y : SL m K) :
    MulAut.conj (cMid A) (midEmbed m K y) =
      midEmbed m K (CatalogueBHigherLinearAction.slConjugation m K A y) := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  have h1 : (midM (A⁻¹).val * midM A.val : Matrix (Fin (m + 2)) (Fin (m + 2)) K) = 1 := by
    rw [← midM_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, midM_one]
  show (midM A.val * dd m _) * midM (y : Matrix (Fin m) (Fin m) K) =
    midM ((CatalogueBHigherLinearAction.slConjugation m K A y : SL m K) : Matrix (Fin m) (Fin m) K)
        *
      (midM A.val * dd m _)
  rw [CatalogueBHigherLinearAction.slConjugation_matrix, midM_mul, midM_mul]
  have e1 : midM A.val * dd m ((A.det⁻¹ : Kˣ) : K) * midM (y : Matrix (Fin m) (Fin m) K) =
      midM A.val * midM (y : Matrix (Fin m) (Fin m) K) * dd m ((A.det⁻¹ : Kˣ) : K) := by
    rw [mul_assoc, dd_comm_midM, ← mul_assoc]
  have e2 : midM A.val * midM (y : Matrix (Fin m) (Fin m) K) * midM (A⁻¹).val *
      (midM A.val * dd m ((A.det⁻¹ : Kˣ) : K)) = midM A.val * midM (y : Matrix (Fin m) (Fin m) K) *
        (midM (A⁻¹).val * midM A.val) * dd m ((A.det⁻¹ : Kˣ) : K) := by simp only [mul_assoc]
  rw [e1, e2, h1, mul_one]

theorem slConj_toGL (w z : SL m K) :
    CatalogueBHigherLinearAction.slConjugation m K (Matrix.SpecialLinearGroup.toGL w) z =
      MulAut.conj w z := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [CatalogueBHigherLinearAction.toGL_slConjugation, MulAut.conj_apply, map_mul, map_mul, map_inv]

theorem conj_diag1_midEmbed (t : Kˣ) (x : SL m K) :
    CatalogueBHigherLinearAction.slConjugation (m + 2) K (diag1 (m + 2) K t) (midEmbed m K x) =
      midEmbed m K x := by
  apply Subtype.ext
  rw [CatalogueBHigherLinearAction.slConjugation_matrix]
  have hv : (diag1 (m + 2) K t).val = dd m (t : K) := by
    show Matrix.diagonal _ = Matrix.diagonal _
    congr 1; funext i
    by_cases h : i = 0
    · subst h; simp
    · have : i.val ≠ 0 := fun h' => h (Fin.ext h')
      simp [h, this]
  have : (dd m (t : K)) * ((diag1 (m + 2) K t)⁻¹).val = 1 := by
    rw [← hv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [hv, coe_midEmbed, dd_comm_midM, mul_assoc, this, mul_one]

theorem transfer (m : ℕ) (K : Type) [Field K] (t : Kˣ) (σ : K ≃+* K) (ε : ℕ) (hε : ε ≤ 1)
    (η : Fin m → Kˣ) : ∃ c : SL (m + 2) K, ∀ x : SL m K,
      (MulAut.conj c * slStd (m + 2) K t σ ε) (midEmbed m K x) =
        midEmbed m K ((slConjD (n := m) η * (slFld (n := m) σ * slTau m K ^ ε) : MulAut (SL m K)) x)
            := by
  interval_cases ε
  · refine ⟨cMid (diagGL η), fun x => ?_⟩
    have h : slStd (m + 2) K t σ 0 (midEmbed m K x) = midEmbed m K (slFld σ x) := by
      show CatalogueBHigherLinearAction.slConjugation (m + 2) K (diag1 (m + 2) K t)
        (slFld σ (midEmbed m K x)) = _
      rw [← midEmbed_fld, conj_diag1_midEmbed]
    show MulAut.conj (cMid (diagGL η)) (slStd (m + 2) K t σ 0 (midEmbed m K x)) = _
    rw [h, conj_cMid]
    rfl
  · refine ⟨cMid (diagGL η * Matrix.SpecialLinearGroup.toGL (wAnti m K)), fun x => ?_⟩
    have h : slStd (m + 2) K t σ 1 (midEmbed m K x) = midEmbed m K (slFld σ (slDual m K x)) := by
      show CatalogueBHigherLinearAction.slConjugation (m + 2) K (diag1 (m + 2) K t)
        (slFld σ (slDual (m + 2) K (midEmbed m K x))) = _
      rw [← midEmbed_dual, ← midEmbed_fld, conj_diag1_midEmbed]
    have hR : (slConjD (n := m) η * (slFld (n := m) σ * slTau m K ^ 1) : MulAut (SL m K)) x =
        CatalogueBHigherLinearAction.slConjugation m K
          (diagGL η * Matrix.SpecialLinearGroup.toGL (wAnti m K)) (slFld σ (slDual m K x)) := by
      have e : ∀ (A B : GL (Fin m) K) (z : SL m K),
          CatalogueBHigherLinearAction.slConjugation m K (A * B) z =
            CatalogueBHigherLinearAction.slConjugation m K A
              (CatalogueBHigherLinearAction.slConjugation m K B z) := by
        intro A B z; rw [map_mul]; rfl
      rw [e, slConj_toGL, pow_one]
      show slConjD η (slFld σ (MulAut.conj (wAnti m K) (slDual m K x))) = slConjD η _
      simp only [MulAut.conj_apply, map_mul, map_inv, slFld_wAnti]
    rw [MulAut.mul_apply, h, conj_cMid, hR]

end NikolovSegal.Quasisimple.LargeField.A
