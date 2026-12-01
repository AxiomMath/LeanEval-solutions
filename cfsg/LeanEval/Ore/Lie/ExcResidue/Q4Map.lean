module

public import LeanEval.Ore.Lie.ExcResidue.Q4Fpf

/-!
# Transport of transvection words and layer matrices along a ring homomorphism
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

variable {K₁ K₂ : Type} [Field K₁] [Field K₂] (f : K₁ →+* K₂)

/-- map the coefficients of a word -/
@[expose] def mapWord {m : ℕ} (l : List (Fin (m + 1) × Fin (m + 1) × K₁)) :
    List (Fin (m + 1) × Fin (m + 1) × K₂) :=
  l.map fun p => (p.1, p.2.1, f p.2.2)

theorem map_tvc (m : ℕ) (i k : Fin (m + 1)) (c : K₁) :
    Matrix.SpecialLinearGroup.map f (tvc K₁ m i k c) = tvc K₂ m i k (f c) := by
  by_cases h : i = k
  · simp [tvc, h]
  · simp only [tvc, dif_neg h]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.map_apply_coe]
    ext a b
    simp only [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> simp_all

theorem map_twProdC (m : ℕ) (l : List (Fin (m + 1) × Fin (m + 1) × K₁)) :
    Matrix.SpecialLinearGroup.map f (twProdC K₁ m l) = twProdC K₂ m (mapWord f l) := by
  induction l with
  | nil => simp [twProdC, mapWord]
  | cons a l ih =>
    simp only [twProdC, mapWord, List.map_cons, List.prod_cons, map_mul] at ih ⊢
    rw [map_tvc, ih]

theorem mapWord_twFlipC (m : ℕ) (l : List (Fin (m + 1) × Fin (m + 1) × K₁)) :
    mapWord f (twFlipC l) = twFlipC (mapWord f l) := by
  simp [mapWord, twFlipC, List.map_map, Function.comp_def]

theorem layMatK_map (τ : Tag) (L : List (Fin τ.rank → ℤ)) (δ : Fin τ.rank → ℤ) (c : K₁) :
    layMatK τ K₂ L δ (f c) = (layMatK τ K₁ L δ c).map f := by
  ext i j
  simp only [layMatK, Matrix.of_apply, Matrix.map_apply, map_add, apply_ite f, map_one, map_zero]

theorem layProdK_map (τ : Tag) (L : List (Fin τ.rank → ℤ)) (ds : List ((Fin τ.rank → ℤ) × K₁)) :
    layProdK τ K₂ L (ds.map fun p => (p.1, f p.2)) = (layProdK τ K₁ L ds).map f := by
  induction ds with
  | nil =>
    simp only [layProdK, List.map_nil, List.prod_nil]
    exact (Matrix.map_one f (map_zero f) (map_one f)).symm
  | cons p ds ih =>
    simp only [layProdK, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, layMatK_map, Matrix.map_mul]

theorem rootWord_mapWord {m : ℕ} {τ : Tag} (node : Fin m → Fin τ.rank)
    (l : List (Fin (m + 1) × Fin (m + 1) × K₁)) :
    rootWord node (mapWord f l) = (rootWord node l).map fun p => (p.1, f p.2) := by
  simp [rootWord, mapWord, List.map_map, Function.comp_def]

end CFSG.LeanEval.Ore.ExcResidue
