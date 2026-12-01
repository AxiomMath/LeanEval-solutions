module

public import Mathlib
public import CFSG.Open.StatedDefs

/-!
# Unipotent elements of `Ω⁺_{2n}(K)` (helper for `LieMinIndexOPlus`)

Matrix-level constructions on `GL (Fin n ⊕ Fin n) K` for the quadratic form
`Q(x, y) = x ⬝ᵥ y`: the Levi elements `levHom g = diag(g, g⁻ᵀ)` and the abelian unipotent
elements `lamHom j w = [[1, B_j(w)], [0, 1]]`, `B_j(w) = w e_jᵀ - e_j wᵀ`, all of which are
isometries, together with the conjugation formula.
-/

@[expose] public section

namespace RandomGeneration.OPlus

open Matrix
open scoped commutatorElement

variable {K : Type} [Field K] {n : ℕ}

/-- The plus-type quadratic form `Q(x, y) = ∑ xᵢ yᵢ`. -/
def Qp (K : Type) [Field K] (n : ℕ) (v : Fin n ⊕ Fin n → K) : K :=
  ∑ i, v (Sum.inl i) * v (Sum.inr i)

theorem Qp_eq : CFSG.Open.StatedQuadPlus n K = Qp K n := rfl

/-- `1 + a bᵀ` as a unit when `bᵀ a = 0`. -/
def unipt (a b : Fin n → K) (h : b ⬝ᵥ a = 0) : GL (Fin n) K where
  val := 1 + vecMulVec a b
  inv := 1 - vecMulVec a b
  val_inv := by
    have hm : vecMulVec a b * vecMulVec a b = 0 := by
      rw [vecMulVec_mul_vecMulVec, h]; simp
    have : (1 + vecMulVec a b) * (1 - vecMulVec a b) = 1 - vecMulVec a b * vecMulVec a b := by
      noncomm_ring
    rw [this, hm]; simp
  inv_val := by
    have hm : vecMulVec a b * vecMulVec a b = 0 := by
      rw [vecMulVec_mul_vecMulVec, h]; simp
    have : (1 - vecMulVec a b) * (1 + vecMulVec a b) = 1 - vecMulVec a b * vecMulVec a b := by
      noncomm_ring
    rw [this, hm]; simp

@[simp] theorem unipt_val (a b : Fin n → K) (h : b ⬝ᵥ a = 0) :
    (unipt a b h : Matrix (Fin n) (Fin n) K) = 1 + vecMulVec a b := rfl

theorem unipt_mulVec (a b : Fin n → K) (h : b ⬝ᵥ a = 0) (w : Fin n → K) :
    (unipt a b h : Matrix (Fin n) (Fin n) K) *ᵥ w = w + (b ⬝ᵥ w) • a := by
  rw [unipt_val, add_mulVec, one_mulVec, vecMulVec_mulVec]
  simp

/-- The Levi embedding `g ↦ diag(g, g⁻ᵀ)`. -/
def levHom (K : Type) [Field K] (n : ℕ) : GL (Fin n) K →* GL (Fin n ⊕ Fin n) K where
  toFun g :=
    ⟨fromBlocks (g : Matrix _ _ K) 0 0 ((g⁻¹ : GL (Fin n) K) : Matrix _ _ K)ᵀ,
     fromBlocks ((g⁻¹ : GL (Fin n) K) : Matrix _ _ K) 0 0 (g : Matrix _ _ K)ᵀ,
     by
      rw [fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, ← Matrix.transpose_mul,
        Units.mul_inv, Units.inv_mul, Matrix.transpose_one]
      exact fromBlocks_one,
     by
      rw [fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, ← Matrix.transpose_mul,
        Units.mul_inv, Units.inv_mul, Matrix.transpose_one]
      exact fromBlocks_one⟩
  map_one' := by
    ext1
    simp [fromBlocks_one]
  map_mul' g h := by
    ext1
    simp only [Units.val_mul, fromBlocks_multiply, _root_.mul_inv_rev, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.transpose_mul]

theorem levHom_val (g : GL (Fin n) K) :
    (levHom K n g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      fromBlocks (g : Matrix _ _ K) 0 0 ((g⁻¹ : GL (Fin n) K) : Matrix _ _ K)ᵀ := rfl

theorem levHom_inv_val (g : GL (Fin n) K) :
    ((levHom K n g)⁻¹ : GL (Fin n ⊕ Fin n) K).val =
      fromBlocks ((g⁻¹ : GL (Fin n) K) : Matrix _ _ K) 0 0 (g : Matrix _ _ K)ᵀ := rfl

theorem Qp_apply (v : Fin n ⊕ Fin n → K) : Qp K n v = (v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inr) := rfl

theorem Qp_levHom (g : GL (Fin n) K) (v : Fin n ⊕ Fin n → K) :
    Qp K n ((levHom K n g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ v) = Qp K n v := by
  rw [levHom_val, Qp_apply, Qp_apply, fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  show (g.val *ᵥ (v ∘ Sum.inl)) ⬝ᵥ ((g⁻¹ : GL (Fin n) K).val.transpose *ᵥ (v ∘ Sum.inr)) = _
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec]
  simp [Function.comp_def]

/-- The alternating matrix `w e_jᵀ - e_j wᵀ`. -/
def bmat (j : Fin n) (w : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  vecMulVec w (Pi.single j 1) - vecMulVec (Pi.single j 1) w

theorem bmat_add (j : Fin n) (w w' : Fin n → K) : bmat j (w + w') = bmat j w + bmat j w' := by
  ext a b; simp [bmat, vecMulVec_apply]; ring

theorem bmat_zero (j : Fin n) : bmat j (0 : Fin n → K) = 0 := by
  ext a b; simp [bmat, vecMulVec_apply]

theorem bmat_neg (j : Fin n) (w : Fin n → K) : bmat j (-w) = - bmat j w := by
  ext a b; simp [bmat, vecMulVec_apply]; ring

theorem bmat_mulVec_dot (j : Fin n) (w y : Fin n → K) : bmat j w *ᵥ y ⬝ᵥ y = 0 := by
  simp only [bmat, sub_mulVec, vecMulVec_mulVec, sub_dotProduct]
  simp [dotProduct_comm]
  ring

/-- `[[1, B_j(w)], [0, 1]]`. -/
def lamHom (K : Type) [Field K] (n : ℕ) (j : Fin n) :
    Multiplicative (Fin n → K) →* GL (Fin n ⊕ Fin n) K where
  toFun w :=
    ⟨fromBlocks 1 (bmat j (Multiplicative.toAdd w)) 0 1,
     fromBlocks 1 (bmat j (-Multiplicative.toAdd w)) 0 1,
     by
      rw [fromBlocks_multiply]
      simp [bmat_neg],
     by
      rw [fromBlocks_multiply]
      simp [bmat_neg]⟩
  map_one' := by
    ext1
    simp [bmat_zero]
  map_mul' w w' := by
    ext1
    simp [fromBlocks_multiply, bmat_add, add_comm]

theorem lamHom_val (j : Fin n) (w : Fin n → K) :
    (lamHom K n j (Multiplicative.ofAdd w) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      fromBlocks 1 (bmat j w) 0 1 := rfl

theorem Qp_lamHom (j : Fin n) (w : Fin n → K) (v : Fin n ⊕ Fin n → K) :
    Qp K n ((lamHom K n j (Multiplicative.ofAdd w) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
      *ᵥ v) = Qp K n v := by
  rw [lamHom_val, Qp_apply, Qp_apply, fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, zero_add, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr]
  have := bmat_mulVec_dot j w (v ∘ Sum.inr)
  simp only [Function.comp_def] at this
  simp only [add_dotProduct, this, add_zero]

/-- Conjugation of `lamHom` by a Levi element fixing `e_j`. -/
theorem levHom_conj_lamHom (j : Fin n) (g : GL (Fin n) K) (hg : (g : Matrix _ _ K) *ᵥ Pi.single j 1 = Pi.single j 1)
    (w : Fin n → K) :
    levHom K n g * lamHom K n j (Multiplicative.ofAdd w) * (levHom K n g)⁻¹ =
      lamHom K n j (Multiplicative.ofAdd ((g : Matrix _ _ K) *ᵥ w)) := by
  ext1
  rw [Units.val_mul, Units.val_mul, levHom_inv_val, levHom_val, lamHom_val, lamHom_val]
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_one, Matrix.one_mul]
  have h1 : (g : Matrix (Fin n) (Fin n) K) * (g⁻¹ : GL (Fin n) K) = 1 := Units.mul_inv g
  have h2 : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * (g : Matrix _ _ K)ᵀ = 1 := by
    rw [← transpose_mul, Units.mul_inv, transpose_one]
  rw [h1, h2]
  congr 2
  rw [bmat, bmat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, hg, vecMul_transpose, hg]
  rw [vecMul_transpose]

theorem comm_aux {R : Type*} [Ring R] (x y m : R) (h1 : x * y = m) (h2 : y * x = 0)
    (hx : x * x = 0) (hy : y * y = 0) (hm1 : m * x = 0) (hm2 : x * m = 0) (hm3 : m * y = 0)
    (hm4 : y * m = 0) (hmm : m * m = 0) :
    (1 + x) * (1 + y) * (1 - x) * (1 - y) = 1 + m := by
  have hU : (1 + x) * (1 + y) = 1 + x + y + m := by rw [← h1]; noncomm_ring
  have hV : (1 - x) * (1 - y) = 1 - x - y + m := by rw [← h1]; noncomm_ring
  have e1 : x * (1 - x - y + m) = x - x * x - x * y + x * m := by noncomm_ring
  have e2 : y * (1 - x - y + m) = y - y * x - y * y + y * m := by noncomm_ring
  have e3 : m * (1 - x - y + m) = m - m * x - m * y + m * m := by noncomm_ring
  have e0 : (1 + x + y + m) * (1 - x - y + m) =
      (1 - x - y + m) + x * (1 - x - y + m) + y * (1 - x - y + m) + m * (1 - x - y + m) := by
    noncomm_ring
  calc (1 + x) * (1 + y) * (1 - x) * (1 - y)
      = ((1 + x) * (1 + y)) * ((1 - x) * (1 - y)) := by simp only [mul_assoc]
    _ = 1 + m := by
      rw [hU, hV, e0, e1, e2, e3, hx, h1, hm2, h2, hy, hm4, hm1, hm3, hmm]
      abel

theorem unipt_comm {i j : Fin n} (hij : i ≠ j) (t : Fin n → K) (hti : t i = 0) (htj : t j = 0) :
    ⁅unipt (Pi.single i (1 : K)) (Pi.single j 1) (by simp [hij.symm]),
      unipt (Pi.single j (1 : K)) t (by simpa using htj)⁆ =
      unipt (Pi.single i (1 : K)) t (by simpa using hti) := by
  ext1
  simp only [commutatorElement_def, Units.val_mul]
  show (1 + vecMulVec (Pi.single i 1) (Pi.single j 1)) * (1 + vecMulVec (Pi.single j 1) t) *
      (1 - vecMulVec (Pi.single i 1) (Pi.single j 1)) * (1 - vecMulVec (Pi.single j 1) t) =
    1 + vecMulVec (Pi.single i 1) t
  apply comm_aux <;>
    simp [vecMulVec_mul_vecMulVec, hti, htj, hij, hij.symm]

/-- The group `Ω⁺_{2n}(K)` as a subgroup of `GL`. -/
abbrev Om (K : Type) [Field K] (n : ℕ) : Subgroup (GL (Fin n ⊕ Fin n) K) :=
  CFSG.Open.StatedOmega (CFSG.Open.StatedQuadPlus n K)

theorem comm_mem_Om {A B : GL (Fin n ⊕ Fin n) K}
    (hA : ∀ v, Qp K n ((A : Matrix _ _ K) *ᵥ v) = Qp K n v)
    (hB : ∀ v, Qp K n ((B : Matrix _ _ K) *ᵥ v) = Qp K n v) : ⁅A, B⁆ ∈ Om K n :=
  Subgroup.commutator_mem_commutator (Subgroup.subset_closure hA) (Subgroup.subset_closure hB)

theorem levHom_unipt_mem {i j : Fin n} (hij : i ≠ j) (t : Fin n → K) (hti : t i = 0)
    (htj : t j = 0) :
    levHom K n (unipt (Pi.single i (1 : K)) t (by simpa using hti)) ∈ Om K n := by
  rw [← unipt_comm hij t hti htj, map_commutatorElement]
  exact comm_mem_Om (Qp_levHom _) (Qp_levHom _)

theorem lamHom_single_mem (j k : Fin n) (u : K) (hm : ∃ m, m ≠ k ∧ m ≠ j) :
    lamHom K n j (Multiplicative.ofAdd (Pi.single k u)) ∈ Om K n := by
  by_cases hkj : k = j
  · subst hkj
    have h0 : bmat k (Pi.single k u : Fin n → K) = 0 := by
      ext a b
      simp only [bmat, Matrix.sub_apply, vecMulVec_apply, Matrix.zero_apply]
      by_cases ha : a = k <;> by_cases hb : b = k <;> simp [Pi.single_apply, ha, hb]
    have : lamHom K n k (Multiplicative.ofAdd (Pi.single k u)) = 1 := by
      ext1
      rw [lamHom_val, h0]
      simp [fromBlocks_one]
    rw [this]; exact one_mem _
  · obtain ⟨m, hmk, hmj⟩ := hm
    have hd : (u • (Pi.single m (1 : K) : Fin n → K)) ⬝ᵥ Pi.single k 1 = 0 := by
      simp [Pi.single_apply, hmk]
    set M := unipt (Pi.single k (1 : K)) (u • (Pi.single m (1 : K) : Fin n → K)) hd with hM
    have hMj : (M : Matrix _ _ K) *ᵥ Pi.single j 1 = Pi.single j 1 := by
      rw [hM, unipt_mulVec]
      simp [Pi.single_apply, hmj]
    have hMm : (M : Matrix _ _ K) *ᵥ Pi.single m 1 = Pi.single m 1 + Pi.single k u := by
      rw [hM, unipt_mulVec]
      ext a
      by_cases ha : a = k <;> simp [Pi.single_apply, ha, hmk]
    have key := levHom_conj_lamHom j M hMj (Pi.single m 1)
    rw [hMm] at key
    have hc : ⁅levHom K n M, lamHom K n j (Multiplicative.ofAdd (Pi.single m 1))⁆ ∈ Om K n :=
      comm_mem_Om (Qp_levHom _) (Qp_lamHom _ _)
    have : ⁅levHom K n M, lamHom K n j (Multiplicative.ofAdd (Pi.single m 1))⁆ =
        lamHom K n j (Multiplicative.ofAdd (Pi.single k u)) := by
      rw [commutatorElement_def, key, add_comm, ofAdd_add, map_mul, mul_inv_cancel_right]
    rw [← this]; exact hc

theorem exists_ne_ne (hn : 3 ≤ n) (k j : Fin n) : ∃ m : Fin n, m ≠ k ∧ m ≠ j := by
  by_contra h
  push Not at h
  have : (Finset.univ : Finset (Fin n)) ⊆ {k, j} := fun m _ => by
    by_cases hmk : m = k
    · simp [hmk]
    · simp [h m hmk]
  have := Finset.card_le_card this
  have h2 := Finset.card_le_two (a := k) (b := j)
  simp at this
  omega

theorem lamHom_mem (hn : 3 ≤ n) (j : Fin n) (w : Fin n → K) :
    lamHom K n j (Multiplicative.ofAdd w) ∈ Om K n := by
  have hs : ∀ s : Finset (Fin n), lamHom K n j (Multiplicative.ofAdd (∑ k ∈ s, Pi.single k (w k)))
      ∈ Om K n := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, ofAdd_zero, map_one]
      exact one_mem _
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ofAdd_add, map_mul]
      exact mul_mem (lamHom_single_mem j a _ (exists_ne_ne hn a j)) ih
  have : w = ∑ k, Pi.single k (w k) := (Finset.univ_sum_single w).symm
  rw [this]; exact hs _

end RandomGeneration.OPlus
