module

public import LeanEval.Ore.Lie.POmegaPlus.SiegelBigCell
public import CFSG.FeitThompson.Representations.SymplecticBasesAlternatingForms
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Parity of ranks of lower-left blocks of isometries (toward `omega_rankC_even`)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix Module

variable {n : ℕ} {K : Type} [Field K]

/-- An alternating matrix has even rank. -/
theorem alt_rank_even (N : Matrix (Fin n) (Fin n) K) (hN : Alt N) : Even N.rank := by
  classical
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.ker N.mulVecLin)
  have hrank : finrank K U = N.rank := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hU
    have h2 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    have h3 : finrank K (Fin n → K) = n := by simp
    rw [Matrix.rank]
    omega
  let β : LinearMap.BilinForm K (Fin n → K) := Matrix.toBilin' N
  have hβ : ∀ x y : Fin n → K, β x y = x ⬝ᵥ (N *ᵥ y) := fun x y => Matrix.toBilin'_apply' N x y
  let βU : LinearMap.BilinForm K U := β.restrict U
  have halt : βU.IsAlt := by
    intro u
    show β u u = 0
    rw [hβ]; exact hN u
  have hsep : βU.SeparatingLeft := by
    intro u hu
    have h0 : ∀ y : Fin n → K, (u : Fin n → K) ⬝ᵥ (N *ᵥ y) = 0 := by
      intro y
      obtain ⟨k, hk, w, hw, hyw⟩ := Submodule.mem_sup.1 (hU.sup_eq_top ▸ Submodule.mem_top (x := y))
      rw [← hyw, Matrix.mulVec_add, dotProduct_add]
      have hk' : N *ᵥ k = 0 := hk
      rw [hk', dotProduct_zero, zero_add]
      have := hu ⟨w, hw⟩
      simpa [βU, hβ] using this
    have h1 : Nᵀ *ᵥ (u : Fin n → K) = 0 := by
      funext i
      have := h0 (Pi.single i 1)
      rw [dotProduct_comm, mulVec_dotProduct'] at this
      simpa using this
    have h2 : N *ᵥ (u : Fin n → K) = 0 := by
      have := hN.transpose_eq_neg
      rw [this, Matrix.neg_mulVec] at h1
      exact neg_eq_zero.mp h1
    have hmem : (u : Fin n → K) ∈ LinearMap.ker N.mulVecLin := h2
    exact Subtype.ext (by simpa using (Submodule.disjoint_def.1 hU.disjoint) u hmem u.2)
  obtain ⟨m, hm⟩ := CFSG.FeitThompson.even_finrank_of_isAlt_of_separatingLeft βU halt hsep
  exact ⟨m, by rw [← hrank, hm]; ring⟩



theorem finrank_ker_mulVecLin (M : Matrix (Fin n) (Fin n) K) :
    finrank K (LinearMap.ker M.mulVecLin) + M.rank = n := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h3 : finrank K (Fin n → K) = n := by simp
  rw [Matrix.rank]; omega

/-- polarised form of `Alt (Aᵀ C)` -/
theorem alt_polar {A C : Matrix (Fin n) (Fin n) K} (hAC : Alt (Aᵀ * C)) (x y : Fin n → K) :
    (A *ᵥ x) ⬝ᵥ (C *ᵥ y) = - ((A *ᵥ y) ⬝ᵥ (C *ᵥ x)) := by
  have h := hAC (x + y)
  have hx := hAC x
  have hy := hAC y
  simp only [← Matrix.mulVec_mulVec, ← mulVec_dotProduct', Matrix.mulVec_add, dotProduct_add,
    add_dotProduct] at h hx hy
  rw [hx, hy, zero_add, add_zero] at h
  linear_combination h

theorem rank_mul_of_ker_le (A C : Matrix (Fin n) (Fin n) K)
    (h : LinearMap.ker Aᵀ.mulVecLin ≤ LinearMap.range C.mulVecLin) :
    (Aᵀ * C).rank + n = C.rank + A.rank := by
  classical
  set U := LinearMap.range C.mulVecLin with hU
  set π := Aᵀ.mulVecLin with hπ
  have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : finrank K (Submodule.comap U.subtype (LinearMap.ker π)) = finrank K (LinearMap.ker π) :=
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  have h3 : (Aᵀ * C).rank = finrank K (Submodule.map π U) := by
    rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
  have h4 := LinearMap.finrank_range_add_finrank_ker π
  have h5 : finrank K (Fin n → K) = n := by simp
  have h6 : A.rank = Aᵀ.rank := (Matrix.rank_transpose A).symm
  have e1 : Aᵀ.rank = finrank K π.range := rfl
  have e2 : C.rank = finrank K U := rfl
  omega

theorem dot_mulVec_transpose (C : Matrix (Fin n) (Fin n) K) (x v : Fin n → K) :
    x ⬝ᵥ (Cᵀ *ᵥ v) = (C *ᵥ x) ⬝ᵥ v := (mulVec_dotProduct' C x v).symm

/-- If `Aᵀ C` is alternating and `[A; C]` is injective, then `ker Cᵀ ≤ range A`. -/
theorem ker_transpose_le_range (A C : Matrix (Fin n) (Fin n) K) (hAC : Alt (Aᵀ * C))
    (hinj : ∀ x, A *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) :
    LinearMap.ker Cᵀ.mulVecLin ≤ LinearMap.range A.mulVecLin := by
  classical
  have hW : (LinearMap.ker C.mulVecLin).map A.mulVecLin ≤ LinearMap.ker Cᵀ.mulVecLin := by
    rintro _ ⟨k, hk, rfl⟩
    have hk' : C *ᵥ k = 0 := hk
    show Cᵀ *ᵥ (A *ᵥ k) = 0
    funext i
    have h := alt_polar hAC k (Pi.single i 1)
    rw [hk', dotProduct_zero] at h
    have h2 : (Pi.single i (1 : K) : Fin n → K) ⬝ᵥ (Cᵀ *ᵥ (A *ᵥ k)) = 0 := by
      rw [dot_mulVec_transpose, dotProduct_comm]
      simpa using h
    simpa using h2
  have hinj' : Function.Injective ((A.mulVecLin).domRestrict (LinearMap.ker C.mulVecLin)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ⟨k, hk⟩ hk0
    have hk' : C *ᵥ k = 0 := hk
    have : A *ᵥ k = 0 := hk0
    exact Subtype.ext (hinj k this hk')
  have h1 : finrank K ((LinearMap.ker C.mulVecLin).map A.mulVecLin) = finrank K (LinearMap.ker C.mulVecLin) := by
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj hinj'
  have h2 := finrank_ker_mulVecLin C
  have h3 := finrank_ker_mulVecLin Cᵀ
  have h4 : Cᵀ.rank = C.rank := Matrix.rank_transpose C
  have heq := Submodule.eq_of_le_of_finrank_eq hW (by omega)
  rw [← heq]
  rintro _ ⟨k, -, rfl⟩
  exact ⟨k, rfl⟩

/-- **Lemma R**: for `Aᵀ C` alternating and `[A; C]` injective, `rank (Aᵀ C) + n = rank C + rank A`. -/
theorem rank_AtC (A C : Matrix (Fin n) (Fin n) K) (hAC : Alt (Aᵀ * C))
    (hinj : ∀ x, A *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) :
    (Aᵀ * C).rank + n = C.rank + A.rank := by
  apply rank_mul_of_ker_le
  have hCA : Alt (Cᵀ * A) := by
    have : Cᵀ * A = (Aᵀ * C)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [this, hAC.transpose_eq_neg]; exact hAC.neg'
  exact ker_transpose_le_range C A hCA (fun x h1 h2 => hinj x h2 h1)

/-- Parity of ranks: `rank A + rank C ≡ n (mod 2)` for the blocks of an isometry. -/
theorem rank_parity (A C : Matrix (Fin n) (Fin n) K) (hAC : Alt (Aᵀ * C))
    (hinj : ∀ x, A *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) :
    Even (A.rank + C.rank + n) := by
  have h := rank_AtC A C hAC hinj
  obtain ⟨m, hm⟩ := alt_rank_even _ hAC
  exact ⟨m + n, by omega⟩

end CFSG.LeanEval.Ore
