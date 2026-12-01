module

public import LeanEval.Ore.Lie.GLNielsen.NormalFormAux1
public import LeanEval.Ore.Lie.GLNielsen.SchurStep
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Matrix part of the normal form
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Module

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem normal_form_of_data {M : Matrix ι ι K} (hM : IsUnit M.det) {g : Fin 2 → ι → K}
    {m : ℕ} (hm : m + 4 = Fintype.card ι) (l : Fin m → ι → K)
    (hind : LinearIndependent K
      (Sum.elim (fun j : Fin 2 => M⁻¹ *ᵥ g j) (Sum.elim l g)))
    (hdis : Disjoint (Submodule.span K (Set.range (Sum.elim l g)))
        (Submodule.span K (Set.range fun j : Fin 2 => M *ᵥ g j)))
    (hMl : ∀ k, M *ᵥ l k ∈ Submodule.span K (Set.range (Sum.elim l g))) :
    ∃ (Bs : Matrix ι (Fin 2 ⊕ (Fin m ⊕ Fin 2)) K) (Bi : Matrix (Fin 2 ⊕ (Fin m ⊕ Fin 2)) ι K)
      (C' : Matrix (Fin 2) (Fin 2) K) (Bm : Matrix (Fin m) (Fin m) K) (Dm : Matrix (Fin m) (Fin 2) K)
      (Xm : Matrix (Fin 2) (Fin m) K) (Ym : Matrix (Fin 2) (Fin 2) K),
      Bi * Bs = 1 ∧ Bs * Bi = 1 ∧ IsUnit C'.det ∧ M * Bs = Bs * NF0 C' Bm Dm Xm Ym := by
  set c : Fin 2 ⊕ (Fin m ⊕ Fin 2) → ι → K :=
    Sum.elim (fun j : Fin 2 => M⁻¹ *ᵥ g j) (Sum.elim l g) with hc
  have hcard : Fintype.card (Fin 2 ⊕ (Fin m ⊕ Fin 2)) = finrank K (ι → K) := by
    simp; omega
  let b : Basis (Fin 2 ⊕ (Fin m ⊕ Fin 2)) K (ι → K) :=
    basisOfLinearIndependentOfCardEqFinrank hind hcard
  have hb : ∀ i, b i = c i := fun i => by simp [b]
  let pb : Basis ι K (ι → K) := Pi.basisFun K ι
  set Bi := b.toMatrix pb with hBi
  set Bs := pb.toMatrix b with hBs
  have h1 : Bi * Bs = 1 := Basis.toMatrix_mul_toMatrix_flip b pb
  have h2 : Bs * Bi = 1 := Basis.toMatrix_mul_toMatrix_flip pb b
  have hBsc : ∀ i j, Bs i j = c j i := by
    intro i j; simp [hBs, Basis.toMatrix_apply, pb, hb]
  set F := Bi * M * Bs with hF
  have hFe : ∀ j' j, F j' j = b.repr (M *ᵥ c j) j' := by
    intro j' j
    have e1 : ∀ y, b.repr y = Bi *ᵥ y := by
      intro y
      have := Basis.toMatrix_mulVec_repr pb b y
      have e : ⇑(pb.repr y) = y := by funext i; simp [pb]
      rw [← this, e]
    have e2 : F j' j = ((Bi * M) *ᵥ c j) j' := by
      rw [hF, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      simp [hBsc]
    rw [e2, ← Matrix.mulVec_mulVec, e1]
  have hrepr_self : ∀ i, b.repr (c i) = Finsupp.single i 1 := by
    intro i; rw [← hb]; exact b.repr_self i
  have hspanH : Submodule.span K (Set.range (Sum.elim l g))
      = Submodule.span K (b '' Set.range Sum.inr) := by
    congr 1
    rw [← Set.range_comp]; congr 1; funext x; simp [hb, hc]
  have hH0 : ∀ y ∈ Submodule.span K (Set.range (Sum.elim l g)), ∀ i, b.repr y (Sum.inl i) = 0 := by
    intro y hy i
    rw [hspanH, Basis.mem_span_image] at hy
    by_contra h
    have := hy (Finsupp.mem_support_iff.2 h)
    simp at this
  have hmemH : ∀ y, (∀ i, b.repr y (Sum.inl i) = 0) →
      y ∈ Submodule.span K (Set.range (Sum.elim l g)) := by
    intro y h
    rw [hspanH, Basis.mem_span_image]
    intro x hx
    rcases x with i | x
    · exact absurd (Finsupp.mem_support_iff.1 hx) (by simp [h i])
    · exact ⟨x, rfl⟩
  have hFinl : ∀ x j, F x (Sum.inl j) = if Sum.inr (Sum.inr j) = x then 1 else 0 := by
    intro x j
    rw [hFe]
    have : M *ᵥ c (Sum.inl j) = c (Sum.inr (Sum.inr j)) := by
      simp [hc, mulVec_mulVec_inv hM]
    rw [this, hrepr_self, Finsupp.single_apply]
  have hFl : ∀ i k, F (Sum.inl i) (Sum.inr (Sum.inl k)) = 0 := by
    intro i k
    rw [hFe]
    exact hH0 _ (hMl k) i
  have hFN : F = NF0 (fun i j => F (Sum.inl i) (Sum.inr (Sum.inr j)))
      (fun k k' => F (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl k')))
      (fun k j => F (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr j)))
      (fun i k => F (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl k)))
      (fun i j => F (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))) := by
    ext x y
    rcases x with i | k | i <;> rcases y with j | k' | j <;>
      simp [NF0, rowG, colG, fromBlocks, fromCols, fromRows, hFinl, hFl, Matrix.one_apply] <;>
      first | rfl | (erw [Sum.elim_inr]; simp [Matrix.one_apply, eq_comm]) | simp [eq_comm]
  have hMB : M * Bs = Bs * F := by
    rw [hF]; simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hinj : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    rw [← mulVec_inv_mulVec hM x, hx, Matrix.mulVec_zero]
  have hg : LinearIndependent K g := by
    have := hind.comp (fun j : Fin 2 => (Sum.inr (Sum.inr j) : Fin 2 ⊕ (Fin m ⊕ Fin 2)))
      (fun x y h => by simpa using h)
    convert this using 1
    funext j; rfl
  refine ⟨Bs, Bi, fun i j => F (Sum.inl i) (Sum.inr (Sum.inr j)),
    fun k k' => F (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl k')),
    fun k j => F (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr j)),
    fun i k => F (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl k)),
    fun i j => F (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)), h1, h2, ?_, ?_⟩
  · refine (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 ?_)
    have hker : ∀ y : Fin 2 → K, (Matrix.of fun i j => F (Sum.inl i) (Sum.inr (Sum.inr j))) *ᵥ y = 0
        → y = 0 := by
      intro y hy
      have hcoord : ∀ i, b.repr (M *ᵥ (y 0 • g 0 + y 1 • g 1)) (Sum.inl i) = 0 := by
        intro i
        have := congrFun hy i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, hFe,
          Pi.zero_apply] at this
        have e : ∀ j : Fin 2, c (Sum.inr (Sum.inr j)) = g j := fun j => rfl
        simp only [e] at this
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, map_add, map_smul,
          Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        linear_combination this
      have hzH := hmemH _ hcoord
      have hzU : M *ᵥ (y 0 • g 0 + y 1 • g 1) ∈
          Submodule.span K (Set.range fun j : Fin 2 => M *ᵥ g j) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      have hs0 := hinj _ (Submodule.disjoint_def.1 hdis _ hzH hzU)
      funext i
      exact Fintype.linearIndependent_iff.1 hg y (by simpa [Fin.sum_univ_two] using hs0) i
    intro y₁ y₂ h
    have : (Matrix.of fun i j => F (Sum.inl i) (Sum.inr (Sum.inr j))) *ᵥ (y₁ - y₂) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 h
    exact sub_eq_zero.1 (hker _ this)
  · rw [← hFN]; exact hMB

end CFSG.LeanEval.Ore.GLNielsen
