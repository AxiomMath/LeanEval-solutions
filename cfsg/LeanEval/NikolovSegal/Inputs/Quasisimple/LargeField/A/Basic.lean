module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.Defs
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.Layers
public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismData

/-!
# Node `lf-A1`: root subgroups, unitriangular groups and standard automorphisms of `SL_n(K)`

Everything is phrased in `SL n K = Matrix.SpecialLinearGroup (Fin n) K`; the descent to `PSL`
is in `A/Descent.lean`.  Conventions: `U₊ = Ulay 1` is the upper unitriangular group, `Ulay k`
the entries `g i j = δ_ij` for `j < i + k`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix CFSG.ComponentClassification

/-- `SL_n(K)`. -/
abbrev SL (n : ℕ) (K : Type) [Field K] := Matrix.SpecialLinearGroup (Fin n) K

variable {n : ℕ} {K : Type} [Field K]

/-! ### Pattern subgroups -/

/-- The set of unitriangular matrices whose off-diagonal support lies in `P`
(`P` strictly increasing for a rank function `f : Fin n → ℕ` bounded by `n`, and transitive). -/
@[expose] def patSub (n : ℕ) (K : Type) [Field K] (f : Fin n → ℕ) (hf : ∀ i, f i < n)
    (P : Fin n → Fin n → Prop) (hP : ∀ i j, P i j → f i < f j)
    (htr : ∀ i j k, P i j → P j k → P i k) : Subgroup (SL n K) where
  carrier := {g | ∀ i j, ¬ P i j → (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n)
      K) i j}
  mul_mem' := by
    intro g h hg hh i j hij
    have hg' : ∀ a b, ¬ P a b → (g : Matrix (Fin n) (Fin n) K) a b =
        (1 : Matrix (Fin n) (Fin n) K) a b := hg
    have hh' : ∀ a b, ¬ P a b → (h : Matrix (Fin n) (Fin n) K) a b =
        (1 : Matrix (Fin n) (Fin n) K) a b := hh
    have key : ((g * h : SL n K) : Matrix (Fin n) (Fin n) K) =
        1 + ((g : Matrix (Fin n) (Fin n) K) - 1) + ((h : Matrix (Fin n) (Fin n) K) - 1) +
          ((g : Matrix (Fin n) (Fin n) K) - 1) * ((h : Matrix (Fin n) (Fin n) K) - 1) := by
      rw [Matrix.SpecialLinearGroup.coe_mul]; noncomm_ring
    show ((g * h : SL n K) : Matrix (Fin n) (Fin n) K) i j = _
    rw [key]
    simp only [Matrix.add_apply, Matrix.sub_apply]
    have h1 := hg' i j hij
    have h2 := hh' i j hij
    have h3 : (((g : Matrix (Fin n) (Fin n) K) - 1) * ((h : Matrix (Fin n) (Fin n) K) - 1)) i j =
        0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : P i l
      · by_cases hl2 : P l j
        · exact absurd (htr i l j hl hl2) hij
        · simp [Matrix.sub_apply, hh' l j hl2]
      · simp [Matrix.sub_apply, hg' i l hl]
    rw [h3, h1, h2]; simp
  one_mem' := by intro i j _; rfl
  inv_mem' := by
    intro g hg i j hij
    have hg' : ∀ a b, ¬ P a b → (g : Matrix (Fin n) (Fin n) K) a b =
        (1 : Matrix (Fin n) (Fin n) K) a b := hg
    have hm : (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
    set B : Matrix (Fin n) (Fin n) K := ((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) - 1 with hB
    have hBeq : ∀ a b, B a b = - ((g : Matrix (Fin n) (Fin n) K) - 1) a b -
        ∑ l, ((g : Matrix (Fin n) (Fin n) K) - 1) a l * B l b := by
      intro a b
      have e : ((g : Matrix (Fin n) (Fin n) K) - 1) + B + ((g : Matrix (Fin n) (Fin n) K) - 1) * B =
          0 := by
        have e1 : ((g : Matrix (Fin n) (Fin n) K) - 1) + B + ((g : Matrix (Fin n) (Fin n) K) - 1) *
            B =
            (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) - 1 := by
          rw [hB]; noncomm_ring
        rw [e1, hm]; simp
      have := congrFun (congrFun e a) b
      simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply] at this
      linear_combination this
    have claim : ∀ r, ∀ a, n - f a = r → ∀ b, ¬ P a b → B a b = 0 := by
      intro r
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        intro a ha b hab
        rw [hBeq a b]
        have e0 : ((g : Matrix (Fin n) (Fin n) K) - 1) a b = 0 := by
          simp [Matrix.sub_apply, hg' a b hab]
        rw [e0]
        rw [Finset.sum_eq_zero]
        · simp
        · intro l _
          by_cases hl : P a l
          · by_cases hl2 : P l b
            · exact absurd (htr a l b hl hl2) hab
            · have := ih (n - f l) (by have := hP a l hl; have := hf l; have := hf a; omega) l rfl b
                hl2
              simp [this]
          · simp [Matrix.sub_apply, hg' a l hl]
    have := claim _ i rfl j hij
    rw [hB] at this
    have h' := sub_eq_zero.mp (by simpa [Matrix.sub_apply] using this)
    exact h'

theorem mem_patSub {f : Fin n → ℕ} {hf : ∀ i, f i < n} {P : Fin n → Fin n → Prop}
    {hP : ∀ i j, P i j → f i < f j} {htr : ∀ i j k, P i j → P j k → P i k}
    {g : SL n K} :
    g ∈ patSub n K f hf P hP htr ↔
      ∀ i j, ¬ P i j → (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j :=
  Iff.rfl

/-- `U_k`: entries `g i j = δ_ij` unless `i + max k 1 ≤ j`. `Ulay 0 = Ulay 1 = U₊`. -/
@[expose] def Ulay (n : ℕ) (K : Type) [Field K] (k : ℕ) : Subgroup (SL n K) :=
  patSub n K (fun i => i.val) (fun i => i.isLt) (fun i j => i.val + max k 1 ≤ j.val)
    (fun i j h => by omega) (fun i j l h1 h2 => by omega)

/-- Upper unitriangular group. -/
abbrev Uplus (n : ℕ) (K : Type) [Field K] : Subgroup (SL n K) := Ulay n K 1

/-- Lower unitriangular group. -/
@[expose] def Uminus (n : ℕ) (K : Type) [Field K] : Subgroup (SL n K) :=
  patSub n K (fun i => n - 1 - i.val) (fun i => by have := i.isLt; omega) (fun i j => j < i)
    (fun i j h => by have := i.isLt; have := j.isLt; simp only [Fin.lt_def] at h; omega)
    (fun i j l h1 h2 => lt_trans h2 h1)

/-- `U¹`: the upper unitriangular group of the *middle* block (rows/columns `1 … n-2`). -/
@[expose] def Umid (n : ℕ) (K : Type) [Field K] : Subgroup (SL n K) :=
  patSub n K (fun i => i.val) (fun i => i.isLt)
    (fun i j => 0 < i.val ∧ i.val < j.val ∧ j.val + 1 < n)
    (fun i j h => h.2.1) (fun i j l h1 h2 => ⟨h1.1, by omega, h2.2.2⟩)

/-- `V`: unitriangular matrices differing from `1` only in the first row and the last column. -/
@[expose] def Vgrp (n : ℕ) (K : Type) [Field K] : Subgroup (SL n K) :=
  patSub n K (fun i => i.val) (fun i => i.isLt)
    (fun i j => i.val < j.val ∧ (i.val = 0 ∨ j.val + 1 = n))
    (fun i j h => h.1) (fun i j l h1 h2 => by
      obtain ⟨a1, a2⟩ := h1; obtain ⟨b1, b2⟩ := h2
      refine ⟨by omega, ?_⟩; omega)

/-! ### Root elements -/

/-- The root element `x_ij(t) = 1 + t E_ij` (`i ≠ j`). -/
@[expose] def xr (i j : Fin n) (h : i ≠ j) (t : K) : SL n K :=
  ⟨Matrix.transvection i j t, Matrix.det_transvection_of_ne i j h t⟩

theorem xr_val (i j : Fin n) (h : i ≠ j) (t : K) :
    ((xr i j h t : SL n K) : Matrix (Fin n) (Fin n) K) = 1 + Matrix.single i j t := rfl

theorem xr_apply (i j : Fin n) (h : i ≠ j) (t : K) (a b : Fin n) :
    ((xr i j h t : SL n K) : Matrix (Fin n) (Fin n) K) a b =
      (1 : Matrix (Fin n) (Fin n) K) a b + if a = i ∧ b = j then t else 0 := by
  rw [xr_val, Matrix.add_apply, Matrix.single_apply]
  simp [eq_comm]

theorem xr_add (i j : Fin n) (h : i ≠ j) (s t : K) : xr i j h (s + t) = xr i j h s * xr i j h t :=
    by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, xr_val, xr_val, xr_val]
  have h0 : Matrix.single i j s * Matrix.single i j t = (0 : Matrix (Fin n) (Fin n) K) :=
    Matrix.single_mul_single_of_ne s i j i h.symm t
  rw [add_mul, mul_add, mul_add, h0, Matrix.single_add]
  simp only [mul_one, one_mul, add_zero]
  abel

theorem xr_zero (i j : Fin n) (h : i ≠ j) : xr i j h (0 : K) = 1 := by
  apply Subtype.ext
  rw [xr_val]; simp

theorem xr_inv (i j : Fin n) (h : i ≠ j) (t : K) : (xr i j h t)⁻¹ = xr i j h (-t) := by
  rw [inv_eq_iff_mul_eq_one, ← xr_add]; simp [xr_zero]

theorem xr_mem_Ulay (k : ℕ) (i j : Fin n) (h : i ≠ j) (hk : i.val + max k 1 ≤ j.val) (t : K) :
    xr i j h t ∈ Ulay n K k := by
  intro a b hab
  rw [xr_apply]
  have : ¬ (a = i ∧ b = j) := fun ⟨h1, h2⟩ => hab (by subst h1; subst h2; exact hk)
  simp [this]

/-- Commutator relation: `[x_ij(a), x_jk(b)] = x_ik(ab)` for `i, j, k` distinct. -/
theorem comm_aux {R : Type*} [Ring R] (A B C : R) (hAA : A * A = 0) (hBB : B * B = 0)
    (hBA : B * A = 0) (hAB : A * B = C) (hCA : C * A = 0) (hCB : C * B = 0) :
    (1 + A) * (1 + B) * (1 + -A) * (1 + -B) = 1 + C := by
  have e1 : (1 + A) * (1 + B) * (1 + -A) = 1 + B + C := by
    have : (1 + A) * (1 + B) * (1 + -A) = (1 + A + B + A * B) + (-A) + (-(A * A)) + (-(B * A)) +
        (-(A * B * A)) := by noncomm_ring
    rw [this, hAA, hBA, hAB, hCA]; abel
  rw [e1]
  have : (1 + B + C) * (1 + -B) = (1 + B + C) + (-B) + (-(B * B)) + (-(C * B)) := by noncomm_ring
  rw [this, hBB, hCB]; abel

theorem xr_comm_of_ne (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : K) :
    xr i j hij a * xr j k hjk b * (xr i j hij a)⁻¹ * (xr j k hjk b)⁻¹ = xr i k hik (a * b) := by
  apply Subtype.ext
  rw [xr_inv, xr_inv]
  simp only [Matrix.SpecialLinearGroup.coe_mul, xr_val]
  have hAB : Matrix.single i j a * Matrix.single j k b = Matrix.single i k (a * b) :=
    Matrix.single_mul_single_same a i j k b
  have := comm_aux (Matrix.single i j a : Matrix (Fin n) (Fin n) K) (Matrix.single j k b)
      (Matrix.single i k (a * b))
    (Matrix.single_mul_single_of_ne a i j i hij.symm a)
    (Matrix.single_mul_single_of_ne b j k j hjk.symm b)
    (Matrix.single_mul_single_of_ne b j k i hik.symm a) hAB
    (by exact Matrix.single_mul_single_of_ne (a * b) i k i hik.symm a)
    (by exact Matrix.single_mul_single_of_ne (a * b) i k j hjk.symm b)
  simpa only [Matrix.single_neg] using this

/-! ### Torus, field and graph automorphisms -/

/-- Diagonal matrix with unit entries. -/
@[expose] def diagGL (a : Fin n → Kˣ) : GL (Fin n) K where
  val := Matrix.diagonal fun i => (a i : K)
  inv := Matrix.diagonal fun i => ((a i)⁻¹ : Kˣ)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; simp

/-- `diag(t, 1, …, 1)`. -/
@[expose] def diag1 (n : ℕ) (K : Type) [Field K] (t : Kˣ) : GL (Fin n) K :=
  diagGL fun i => if i.val = 0 then t else 1

/-- Conjugation by a diagonal matrix. -/
@[expose] noncomputable def slConjD (a : Fin n → Kˣ) : MulAut (SL n K) :=
  CatalogueBHigherLinearAction.slConjugation n K (diagGL a)

theorem slConjD_xr (a : Fin n → Kˣ) (i j : Fin n) (h : i ≠ j) (t : K) :
    slConjD a (xr i j h t) = xr i j h ((a i : K) * ((a j)⁻¹ : Kˣ) * t) := by
  apply Subtype.ext
  rw [slConjD, CatalogueBHigherLinearAction.slConjugation_matrix]
  have hinv : ((diagGL a)⁻¹ : GL (Fin n) K).val = Matrix.diagonal fun i => (((a i)⁻¹ : Kˣ) : K) :=
      rfl
  have hv : (diagGL a).val = Matrix.diagonal fun i => ((a i : Kˣ) : K) := rfl
  rw [hinv, hv, xr_val]
  ext x y
  rw [xr_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x = i
    · subst hx; simp [h.symm, Units.mul_inv]; intro h1; exact absurd h1 h
    · simp [hx, Ne.symm hx]
  · by_cases hx : x = i ∧ y = j
    · obtain ⟨rfl, rfl⟩ := hx
      simp [hxy, h]
      ring
    · have hx' : ¬ (i = x ∧ j = y) := fun ⟨a, b⟩ => hx ⟨a.symm, b.symm⟩
      simp [hxy, hx, hx']

/-- Field automorphism. -/
@[expose] noncomputable def slFld (σ : K ≃+* K) : MulAut (SL n K) :=
    CatalogueBHigherLinearField.slFieldAut (Fin n) K σ

theorem slFld_xr (σ : K ≃+* K) (i j : Fin n) (h : i ≠ j) (t : K) :
    slFld σ (xr i j h t) = xr i j h (σ t) := by
  apply Subtype.ext
  ext x y
  show σ (((xr i j h t : SL n K) : Matrix (Fin n) (Fin n) K) x y) = _
  rw [xr_apply, xr_apply]
  by_cases hxy : x = i ∧ y = j <;> simp [hxy, Matrix.one_apply]

/-- The graph automorphism `g ↦ g⁻ᵀ`. -/
@[expose] noncomputable def slDual (n : ℕ) (K : Type) [Field K] : MulAut (SL n K) :=
    CatalogueBGraphForm.slGraphAut n K

/-- The sign `±1 ∈ K` of the reversal permutation of `Fin n`. -/
@[expose] noncomputable def revSign (n : ℕ) (K : Type) [Field K] : K :=
  (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤˣ) : ℤ) : K)

theorem revSign_mul_self (n : ℕ) (K : Type) [Field K] : revSign n K * revSign n K = 1 := by
  unfold revSign
  generalize Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) = s
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- The antidiagonal matrix with entries `W a b = 1` for `a + b + 1 = n`, except in column `0`
where the entry is `revSign` (so that `det = 1`). -/
@[expose] noncomputable def wMat (n : ℕ) (K : Type) [Field K] : Matrix (Fin n) (Fin n) K :=
  (Fin.revPerm : Equiv.Perm (Fin n)).toPEquiv.toMatrix *
    Matrix.diagonal (fun j : Fin n => if j.val = 0 then revSign n K else 1)

theorem wMat_apply (a b : Fin n) : wMat n K a b =
    if a.val + b.val + 1 = n then (if b.val = 0 then revSign n K else 1) else 0 := by
  unfold wMat
  rw [Matrix.mul_diagonal]
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases h : a.val + b.val + 1 = n
  · have : Fin.rev a = b := by ext; simp [Fin.val_rev]; omega
    simp [h, this]
  · have : ¬ Fin.rev a = b := by intro h'; apply h; rw [← h']; simp [Fin.val_rev]; omega
    simp [h, this]

theorem wMat_det (n : ℕ) (K : Type) [Field K] : (wMat n K).det = 1 := by
  unfold wMat
  rw [Matrix.det_mul, Matrix.det_permutation, Matrix.det_diagonal]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (Fin.revPerm : Equiv.Perm (Fin 0)) = 1 := Subsingleton.elim _ _
    simp [this]
  · rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
    · simp only [if_true]; unfold revSign; exact (by
        have := revSign_mul_self n K; unfold revSign at this; exact this)
    · intro i _ hi
      have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [this]
    · simp

theorem slDual_val (g : SL n K) :
    ((slDual n K g : SL n K) : Matrix (Fin n) (Fin n) K) =
        (((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K)).transpose :=
  rfl

theorem slDual_xr (i j : Fin n) (h : i ≠ j) (t : K) :
    slDual n K (xr i j h t) = xr j i h.symm (-t) := by
  apply Subtype.ext
  rw [slDual_val, xr_inv, xr_val, xr_val, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_single]

/-- A fixed antidiagonal monomial matrix in `SL_n` (`w e_j = ± e_{n-1-j}`); conjugation by it maps
`U₊` to `U₋` and `x_ij(t)` to `x_{ī j̄}(± t)`, with `ī = n-1-i`. -/
@[expose] noncomputable def wAnti (n : ℕ) (K : Type) [Field K] : SL n K := ⟨wMat n K, wMat_det n K⟩

theorem wAnti_apply (a b : Fin n) :
    ((wAnti n K : SL n K) : Matrix (Fin n) (Fin n) K) a b =
      if a.val + b.val + 1 = n then (if b.val = 0 then revSign n K else 1) else 0 := wMat_apply a b

/-- The graph automorphism preserving `U₊`: `conj(w₀) ∘ dual`. -/
@[expose] noncomputable def slTau (n : ℕ) (K : Type) [Field K] : MulAut (SL n K) :=
  MulAut.conj (wAnti n K) * slDual n K

/-- Standard automorphisms (matching `conjAut (diag t) * fieldAut σ * dualAut ^ ε` on `PSL`):
`conj(diag(t,1,…,1)) · σ · dual^ε`. -/
@[expose] noncomputable def slStd (n : ℕ) (K : Type) [Field K] (t : Kˣ) (σ : K ≃+* K) (ε : ℕ) :
    MulAut (SL n K) :=
  CatalogueBHigherLinearAction.slConjugation n K (diag1 n K t) * slFld σ * slDual n K ^ ε

/-- The sign `W_{a, ā}` (`ā = n-1-a`) of column `ā`... as function of the *column* index. -/
@[expose] noncomputable def wsg (n : ℕ) (K : Type) [Field K] (c : Fin n) : K :=
  if c.val = 0 then revSign n K else 1

theorem wsg_mul_self (c : Fin n) : wsg n K c * wsg n K c = 1 := by
  unfold wsg; split_ifs
  · exact revSign_mul_self n K
  · simp

theorem wMat_apply' (a b : Fin n) : wMat n K a b = if b = Fin.rev a then wsg n K b else 0 := by
  rw [wMat_apply]
  have : (a.val + b.val + 1 = n) ↔ b = Fin.rev a := by
    rw [Fin.ext_iff, Fin.val_rev]; omega
  unfold wsg
  by_cases h : b = Fin.rev a
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

theorem wMat_mul_transpose : wMat n K * (wMat n K).transpose = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev a)]
  · simp only [Matrix.transpose_apply, wMat_apply']
    by_cases hab : a = b
    · subst hab
      simp [wsg_mul_self]
    · have : Fin.rev a ≠ Fin.rev b := fun h => hab (Fin.rev_injective h)
      simp [this, hab]
  · intro c _ hc
    simp only [Matrix.transpose_apply, wMat_apply']
    simp [hc]
  · simp

theorem wAnti_inv_val : (((wAnti n K)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) =
    (wMat n K).transpose := by
  have h1 : (((wAnti n K)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) * wMat n K = 1 := by
    exact congrArg Subtype.val (inv_mul_cancel (wAnti n K))
  calc (((wAnti n K)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K)
      = (((wAnti n K)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) * (wMat n K * (wMat n K).transpose) :=
          by
        rw [wMat_mul_transpose, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

theorem revSign_map (σ : K ≃+* K) : σ (revSign n K) = revSign n K := by
  unfold revSign; simp

theorem slFld_wAnti (σ : K ≃+* K) : slFld σ (wAnti n K) = wAnti n K := by
  apply Subtype.ext
  ext a b
  show σ (wMat n K a b) = wMat n K a b
  rw [wMat_apply']
  by_cases h : b = Fin.rev a
  · simp only [h, if_true]; unfold wsg; split_ifs <;> simp [revSign_map]
  · simp [h]

theorem slTau_val (g : SL n K) :
    ((slTau n K g : SL n K) : Matrix (Fin n) (Fin n) K) =
      wMat n K * (((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K)).transpose * (wMat n K).transpose :=
          by
  show ((wAnti n K * (slDual n K g) * (wAnti n K)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) = _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, wAnti_inv_val]
  rfl

theorem slTau_xr (i j : Fin n) (h : i < j) :
    ∃ s : K, s * s = 1 ∧ ∀ (h' : Fin.rev j ≠ Fin.rev i) (t : K),
      slTau n K (xr i j h.ne t) = xr (Fin.rev j) (Fin.rev i) h' (s * t) := by
  refine ⟨-(wsg n K j * wsg n K i), ?_, fun h' t => ?_⟩
  · have := wsg_mul_self (n := n) (K := K) j
    have := wsg_mul_self (n := n) (K := K) i
    calc -(wsg n K j * wsg n K i) * -(wsg n K j * wsg n K i)
        = (wsg n K j * wsg n K j) * (wsg n K i * wsg n K i) := by ring
      _ = 1 := by simp [*]
  · apply Subtype.ext
    rw [slTau_val, xr_inv, xr_val, xr_val]
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single, mul_add, add_mul,
      mul_one, wMat_mul_transpose]
    ext a b
    have key : ∀ (u : K) (a b : Fin n),
        (wMat n K * Matrix.single j i u * (wMat n K).transpose) a b = wMat n K a j * u *
            wMat n K b i := by
      intro u a b
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [Matrix.single_apply]
        · intro c _ hc; simp [Matrix.single_apply, Ne.symm hc]
        · simp
      · intro c _ hc
        rw [Matrix.mul_apply]
        simp [Matrix.single_apply, Ne.symm hc]
      · simp
    rw [Matrix.add_apply, key, Matrix.add_apply, Matrix.single_apply, wMat_apply', wMat_apply']
    by_cases ha : j = Fin.rev a
    · by_cases hb : i = Fin.rev b
      · have ha' : a = Fin.rev j := by rw [ha]; simp
        have hb' : b = Fin.rev i := by rw [hb]; simp
        subst ha' hb'
        simp only [Fin.rev_rev, if_true, and_self]
        ring
      · have : ¬ (Fin.rev j = a ∧ Fin.rev i = b) := fun ⟨h1, h2⟩ => hb (by rw [← h2]; simp)
        rw [if_pos ha, if_neg hb, if_neg this]; ring
    · have : ¬ (Fin.rev j = a ∧ Fin.rev i = b) := fun ⟨h1, h2⟩ => ha (by rw [← h1]; simp)
      rw [if_neg ha, if_neg this]; ring

theorem wconj_entry (H : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    (wMat n K * H.transpose * (wMat n K).transpose) a b =
      wsg n K (Fin.rev a) * H (Fin.rev b) (Fin.rev a) * wsg n K (Fin.rev b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev b)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev a)]
    · simp [wMat_apply']
    · intro c _ hc; simp [wMat_apply', hc]
    · simp
  · intro c _ hc
    simp [wMat_apply', hc]
  · simp

theorem wconj_entry' (H : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    (wMat n K * H * (wMat n K).transpose) a b =
      wsg n K (Fin.rev a) * H (Fin.rev a) (Fin.rev b) * wsg n K (Fin.rev b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev b)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev a)]
    · simp [wMat_apply']
    · intro c _ hc; simp [wMat_apply', hc]
    · simp
  · intro c _ hc
    simp [wMat_apply', hc]
  · simp

theorem wconj_entry_inv (H : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    ((wMat n K).transpose * H * wMat n K) a b =
      wsg n K a * H (Fin.rev a) (Fin.rev b) * wsg n K b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev b)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev a)]
    · simp [wMat_apply']
    · intro c _ hc
      have : a ≠ Fin.rev c := fun h => hc (by rw [h]; simp)
      simp [wMat_apply', this]
    · simp
  · intro c _ hc
    have : b ≠ Fin.rev c := fun h => hc (by rw [h]; simp)
    simp [wMat_apply', this]
  · simp

theorem conj_wAnti_val (g : SL n K) :
    ((MulAut.conj (wAnti n K) g : SL n K) : Matrix (Fin n) (Fin n) K) =
      wMat n K * (g : Matrix (Fin n) (Fin n) K) * (wMat n K).transpose := by
  rw [MulAut.conj_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    wAnti_inv_val]
  rfl

theorem conj_wAnti_inv_val (g : SL n K) :
    ((MulAut.conj (wAnti n K)⁻¹ g : SL n K) : Matrix (Fin n) (Fin n) K) =
      (wMat n K).transpose * (g : Matrix (Fin n) (Fin n) K) * wMat n K := by
  rw [MulAut.conj_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    inv_inv, wAnti_inv_val]
  rfl

theorem conj_wAnti_Uplus : ∀ g ∈ Uplus n K, MulAut.conj (wAnti n K) g ∈ Uminus n K := by
  intro g hg a b hab
  have hab' : ¬ (b < a) := hab
  rw [conj_wAnti_val, wconj_entry']
  have hlt : a.val ≤ b.val := not_lt.mp hab'
  by_cases hba : a = b
  · subst hba
    have := hg (Fin.rev a) (Fin.rev a) (by simp [Fin.val_rev])
    rw [this]
    have h2 := wsg_mul_self (n := n) (K := K) (Fin.rev a)
    simp [Matrix.one_apply, h2]
  · have hlt' : a.val < b.val := lt_of_le_of_ne hlt (fun h => hba (Fin.ext h))
    have := hg (Fin.rev a) (Fin.rev b) (by simp [Fin.val_rev]; omega)
    rw [this]
    have h1 : (1 : Matrix (Fin n) (Fin n) K) (Fin.rev a) (Fin.rev b) = 0 := by
      rw [Matrix.one_apply_ne]; intro h; exact hba (Fin.rev_injective h)
    rw [h1]
    simp [Matrix.one_apply, hba]

theorem conj_wAnti_inv_Uminus : ∀ g ∈ Uminus n K, MulAut.conj (wAnti n K)⁻¹ g ∈ Uplus n K := by
  intro g hg a b hab
  have hab' : ¬ (a.val + max 1 1 ≤ b.val) := hab
  have hle : b.val ≤ a.val := by omega
  rw [conj_wAnti_inv_val, wconj_entry_inv]
  by_cases hba : a = b
  · subst hba
    have := hg (Fin.rev a) (Fin.rev a) (by simp)
    rw [this]
    have h2 := wsg_mul_self (n := n) (K := K) a
    simp [Matrix.one_apply, h2]
  · have hlt' : b.val < a.val := lt_of_le_of_ne hle (fun h => hba (Fin.ext h.symm))
    have := hg (Fin.rev a) (Fin.rev b) (by simp [Fin.lt_def, Fin.val_rev]; omega)
    rw [this]
    have h1 : (1 : Matrix (Fin n) (Fin n) K) (Fin.rev a) (Fin.rev b) = 0 := by
      rw [Matrix.one_apply_ne]; intro h; exact hba (Fin.rev_injective h)
    rw [h1]
    simp [Matrix.one_apply, hba]

theorem slTau_mem_Ulay (k : ℕ) : ∀ g ∈ Ulay n K k, slTau n K g ∈ Ulay n K k := by
  intro g hg
  have hh : g⁻¹ ∈ Ulay n K k := inv_mem hg
  intro a b hab
  have hab' : ¬ (a.val + max k 1 ≤ b.val) := hab
  rw [slTau_val, wconj_entry]
  have hh' := hh (Fin.rev b) (Fin.rev a) (by simp only [Fin.val_rev]; omega)
  rw [hh']
  by_cases hba : b = a
  · subst hba
    have h2 := wsg_mul_self (n := n) (K := K) (Fin.rev b)
    simp [Matrix.one_apply, h2]
  · have : (1 : Matrix (Fin n) (Fin n) K) (Fin.rev b) (Fin.rev a) = 0 := by
      rw [Matrix.one_apply_ne]; intro h; apply hba; exact (Fin.rev_injective h)
    rw [this]
    simp [Matrix.one_apply, hba, Ne.symm hba]

theorem slTau_Uplus : ∀ g ∈ Uplus n K, slTau n K g ∈ Uplus n K := slTau_mem_Ulay 1

theorem slConjD_mem_Ulay (a : Fin n → Kˣ) (k : ℕ) : ∀ g ∈ Ulay n K k, slConjD a g ∈ Ulay n K k := by
  intro g hg i j hij
  have hg' := hg i j hij
  rw [slConjD, CatalogueBHigherLinearAction.slConjugation_matrix]
  have hinv : ((diagGL a)⁻¹ : GL (Fin n) K).val = Matrix.diagonal fun i => (((a i)⁻¹ : Kˣ) : K) :=
      rfl
  have hv : (diagGL a).val = Matrix.diagonal fun i => ((a i : Kˣ) : K) := rfl
  rw [hinv, hv, Matrix.mul_diagonal, Matrix.diagonal_mul, hg']
  by_cases h : i = j
  · subst h; simp [Matrix.one_apply, Units.mul_inv]
  · simp [Matrix.one_apply, h]

theorem slFld_mem_Ulay (σ : K ≃+* K) (k : ℕ) : ∀ g ∈ Ulay n K k, slFld σ g ∈ Ulay n K k := by
  intro g hg i j hij
  have hg' := hg i j hij
  show σ ((g : Matrix (Fin n) (Fin n) K) i j) = _
  rw [hg']
  by_cases h : i = j
  · subst h; simp [Matrix.one_apply]
  · simp [Matrix.one_apply, h]

/-! ### Entry formulas (added by lfa-unip3) -/

theorem slFld_apply (σ : K ≃+* K) (g : SL n K) (i j : Fin n) :
    ((slFld σ g : SL n K) : Matrix (Fin n) (Fin n) K) i j =
        σ ((g : Matrix (Fin n) (Fin n) K) i j) := by
  show σ ((g : Matrix (Fin n) (Fin n) K) i j) = _
  rfl

theorem slConjD_apply (a : Fin n → Kˣ) (g : SL n K) (i j : Fin n) :
    ((slConjD a g : SL n K) : Matrix (Fin n) (Fin n) K) i j =
      (a i : K) * (g : Matrix (Fin n) (Fin n) K) i j * (((a j)⁻¹ : Kˣ) : K) := by
  rw [slConjD, CatalogueBHigherLinearAction.slConjugation_matrix]
  have hinv : ((diagGL a)⁻¹ : GL (Fin n) K).val = Matrix.diagonal fun i => (((a i)⁻¹ : Kˣ) : K) :=
      rfl
  have hv : (diagGL a).val = Matrix.diagonal fun i => ((a i : Kˣ) : K) := rfl
  rw [hinv, hv, Matrix.mul_diagonal, Matrix.diagonal_mul]

end NikolovSegal.Quasisimple.LargeField.A
