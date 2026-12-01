module

public import LeanEval.Ore.Lie.GLCore.S3Cfg

/-!
# GLCore: auxiliary lemmas for the `q = 3` kernel check

Compatibility of the entry/matrix constructors `s3_compEntry`, `s3_bdEntry`, `s3_bdMat` with ring maps, and a rank-one criterion via vanishing `2 × 2` minors (`rank_le_one_of_minors`).
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

theorem getD_map0 {F G : Type*} [Field F] [Field G] (f : F →+* G) (c : List F) (a : ℕ) :
    (c.map f).getD a 0 = f (c.getD a 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  generalize (getElem? c a : Option F) = o
  cases o <;> simp

theorem s3_compEntry_map {F G : Type*} [Field F] [Field G] (f : F →+* G) (c : List F) (a b : ℕ) :
    CFSG.LeanEval.Ore.RCF.compEntry (c.map f) a b = f (CFSG.LeanEval.Ore.RCF.compEntry c a b) := by
  unfold CFSG.LeanEval.Ore.RCF.compEntry
  simp only [List.length_map, getD_map0]
  split_ifs <;> simp

theorem s3_bdEntry_map {F G : Type*} [Field F] [Field G] (f : F →+* G) :
    ∀ (L : List (List F)) (a b : ℕ),
      CFSG.LeanEval.Ore.RCF.bdEntry (L.map (List.map f)) a b = f (CFSG.LeanEval.Ore.RCF.bdEntry L a b)
  | [], a, b => by simp [CFSG.LeanEval.Ore.RCF.bdEntry]
  | c :: L, a, b => by
    simp only [CFSG.LeanEval.Ore.RCF.bdEntry, List.map_cons, List.length_map]
    split_ifs
    · exact s3_compEntry_map f c a b
    · exact s3_bdEntry_map f L _ _
    · simp

theorem s3_bdMat_map {F G : Type*} [Field F] [Field G] (e : F ≃+* G) (L : List (List F)) (n : ℕ) :
    (CFSG.LeanEval.Ore.RCF.bdMat L n).map e =
      CFSG.LeanEval.Ore.RCF.bdMat (L.map (List.map e)) n := by
  ext a b
  simp only [CFSG.LeanEval.Ore.RCF.bdMat, Matrix.map_apply, Matrix.of_apply]
  exact (s3_bdEntry_map e.toRingHom L a b).symm

theorem rank_le_one_of_minors {K : Type*} [Field K] {n : ℕ} (X : Matrix (Fin n) (Fin n) K)
    (h : ∀ i k j l, X i j * X k l - X i l * X k j = 0) : X.rank ≤ 1 := by
  by_cases hX : X = 0
  · rw [hX]; simp
  · obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hX (by ext p q; exact hno p q)
    have : X = Matrix.vecMulVec (fun k => X k j) (fun l => (X i j)⁻¹ * X i l) := by
      ext k l
      have := h i k j l
      simp only [vecMulVec_apply]
      field_simp
      linear_combination this
    rw [this]
    exact Matrix.rank_vecMulVec_le _ _

end CFSG.LeanEval.Ore.GLCore
