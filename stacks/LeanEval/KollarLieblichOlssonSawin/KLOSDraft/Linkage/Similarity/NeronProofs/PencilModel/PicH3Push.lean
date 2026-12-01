module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicMrow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH3Local

set_option maxSynthPendingDepth 3

/-!
# `PicH3Push`: the order of a pulled-back rational function along a prime divisor
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Order

universe u

namespace KLOS.Lsim

section

variable {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsIntegral C]
  [IsLocallyNoetherian C] [IsNoetherian C]


/-- Order of an integer power of a nonzero rational function. -/
theorem ord_zpow_aux {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] (x : V)
    (f : V.functionField) (hf : f ≠ 0) (n : ℤ) :
    Scheme.ord (f ^ n) x = n * Scheme.ord f x := by
  have hone : Scheme.ord (1 : V.functionField) x = 0 := by
    have h := Scheme.ord_mul (x := x) (one_ne_zero (α := V.functionField))
      (one_ne_zero (α := V.functionField))
    rw [one_mul] at h
    omega
  have hinv : Scheme.ord f⁻¹ x = -Scheme.ord f x := by
    have h := Scheme.ord_mul (x := x) hf (inv_ne_zero hf)
    rw [mul_inv_cancel₀ hf, hone] at h
    omega
  have hpow : ∀ f : V.functionField, f ≠ 0 → ∀ m : ℕ,
      Scheme.ord (f ^ m) x = (m : ℤ) * Scheme.ord f x := by
    intro f hf m
    induction m with
    | zero => simpa using hone
    | succ m ih =>
        rw [pow_succ, Scheme.ord_mul (x := x) (pow_ne_zero m hf) hf, ih]
        push_cast
        ring
  cases n with
  | ofNat m => simpa using hpow f hf m
  | negSucc m =>
      rw [zpow_negSucc, ← inv_pow, hpow _ (inv_ne_zero hf), hinv, Int.negSucc_eq]
      push_cast
      ring

/-- Order of a finite product of integer powers of nonzero rational functions. -/
theorem ord_finsetProd_zpow_aux {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] (x : V)
    {ι : Type*} (S : Finset ι) (a : ι → V.functionField) (n : ι → ℤ) (ha : ∀ i ∈ S, a i ≠ 0) :
    Scheme.ord (∏ i ∈ S, a i ^ n i) x = ∑ i ∈ S, n i * Scheme.ord (a i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := Scheme.ord_mul (x := x) (one_ne_zero (α := V.functionField))
      (one_ne_zero (α := V.functionField))
    rw [one_mul] at h
    simp only [Finset.prod_empty, Finset.sum_empty]
    omega
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      Scheme.ord_mul (x := x) (zpow_ne_zero _ (ha i (by simp)))
        (Finset.prod_ne_zero_iff.mpr fun j hj => zpow_ne_zero _ (ha j (by simp [hj]))),
      ord_zpow_aux x _ (ha i (by simp)), ih fun j hj => ha j (by simp [hj])]

/-- The stalk-level order of the pulled-back local equation is the coefficient of the pullback
divisor. -/
theorem pullDiv_apply_eq_ord
    (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)) (g : C ⟶ Y)
    (hgen : ∀ b : PrimeDivisor Y, g (genericPoint C) ∉ closure {b.genericPoint})
    (Z : PrimeDivisor C) (b : PrimeDivisor Y) (π : PrimeDivisor Y → Y.presheaf.stalk (g Z.genericPoint))
    (hπ : ∀ b, IdealSheafData.stalk b.idealSheaf (g Z.genericPoint) = Ideal.span {π b}) :
    (pullDiv hY g hgen b).1 Z = ((Ring.ord (C.presheaf.stalk Z.genericPoint)
      ((g.stalkMap Z.genericPoint).hom (π b))).toNat : ℤ) := by
  have h1 := stalk_comap_prod_idealSheaf g ({b} : Finset (PrimeDivisor Y)) (fun _ => 1)
    Z.genericPoint π hπ
  rw [pullDiv, effectiveCartierWeilDivisor_apply_of_stalk_eq_span _ _ Z _ (by simpa using h1)]
  rfl

theorem toNat_ord_eq {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] {z : V}
    (hz : coheight z = 1) {a : V.presheaf.stalk z} (ha : a ≠ 0) :
    Scheme.ord (algebraMap (V.presheaf.stalk z) V.functionField a) z =
      ((Ring.ord (V.presheaf.stalk z) a).toNat : ℤ) := by
  have : Ring.KrullDimLE 1 (V.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  have hnz : a ∈ nonZeroDivisors _ := mem_nonZeroDivisors_of_ne_zero ha
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hnz)
  have := Stacks.Chow.ord_algebraMap_eq_ringOrd hz ha (n := k) hk.symm
  rw [this, ← hk]
  simp

/-- **Order of a pulled-back function.** For a dominant `g : C ⟶ Y`, a prime divisor `Z` of `C` and
`f ∈ K(Y)ˣ` whose divisor is supported (at the points specializing to `g(Z)`) on `T`,
`ord_Z(g^* f) = Σ_{b∈T} ord_b(f) · (g^* b)_Z`. -/
theorem ord_dominantFunctionFieldMap_eq_sum_pullDiv
    (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)) (g : C ⟶ Y) [IsDominant g]
    (hgen : ∀ b : PrimeDivisor Y, g (genericPoint C) ∉ closure {b.genericPoint})
    (Z : PrimeDivisor C) (f : Y.functionField) (hf : f ≠ 0) (T : Finset (PrimeDivisor Y))
    (hsupp : ∀ b : PrimeDivisor Y, b.genericPoint ⤳ g Z.genericPoint → b ∉ T →
      Y.ord f b.genericPoint = 0) :
    C.ord (dominantFunctionFieldMap g f) Z.genericPoint =
      ∑ b ∈ T, Y.ord f b.genericPoint * (pullDiv hY g hgen b).1 Z := by
  classical
  set z := Z.genericPoint with hzdef
  have hco : coheight z = 1 := PrimeDivisor.coheight_genericPoint Z
  have : Ring.KrullDimLE 1 (C.presheaf.stalk z) := krullDimLE_of_coheight_le hco.le
  choose π hπ using fun b : PrimeDivisor Y =>
    exists_stalk_eq_span_of_isEffectiveCartierDivisor
      (PrimeDivisor.isEffectiveCartierDivisor_idealSheaf hY b) (g z)
  obtain ⟨u, hu⟩ := exists_unit_decomp hY (g z) T π (fun b _ _ => (hπ b).1)
    (fun b _ => nonZeroDivisors.ne_zero (hπ b).2) f hf hsupp
  have hne : ∀ b : PrimeDivisor Y, (g.stalkMap z).hom (π b) ≠ 0 := fun b =>
    stalkMap_ne_zero_of_notMem g z b (hgen b) (π b) (hπ b).1
  have hne' : ∀ b : PrimeDivisor Y,
      algebraMap (C.presheaf.stalk z) C.functionField ((g.stalkMap z).hom (π b)) ≠ 0 := fun b =>
    (map_ne_zero_iff _ (IsFractionRing.injective (C.presheaf.stalk z) C.functionField)).mpr (hne b)
  have hunz : algebraMap (C.presheaf.stalk z) C.functionField ((g.stalkMap z).hom (u : _)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (C.presheaf.stalk z) C.functionField)).mpr
      ((u.isUnit.map (g.stalkMap z).hom).ne_zero)
  have hmap : dominantFunctionFieldMap g f =
      algebraMap (C.presheaf.stalk z) C.functionField ((g.stalkMap z).hom (u : _)) *
        ∏ b ∈ T.filter (fun b => b.genericPoint ⤳ g z),
          (algebraMap (C.presheaf.stalk z) C.functionField ((g.stalkMap z).hom (π b))) ^
            (Y.ord f b.genericPoint) := by
    conv_lhs => rw [hu]
    rw [map_mul, map_prod, Stacks.Chow.algebraMap_functionField_stalkMap g z]
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [map_zpow₀, Stacks.Chow.algebraMap_functionField_stalkMap g z]
  rw [hmap, Scheme.ord_mul hunz
      (Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (hne' b)),
    Stacks.AlgebraicGeometry.MeromorphicConstant.ord_algebraMap_of_isUnit C hco
      (u.isUnit.map _), zero_add,
    ord_finsetProd_zpow_aux _ _ _ _ fun b _ => hne' b]
  rw [← Finset.sum_filter_add_sum_filter_not T (fun b => b.genericPoint ⤳ g z)]
  have hzero : ∑ b ∈ T.filter (fun b => ¬ b.genericPoint ⤳ g z),
      Y.ord f b.genericPoint * (pullDiv hY g hgen b).1 Z = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    have := mt (pullDiv_apply_ne_zero hY g hgen b Z) (Finset.mem_filter.mp hb).2
    rw [not_not.mp this, mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [toNat_ord_eq hco (hne b), pullDiv_apply_eq_ord hY g hgen Z b π fun b => (hπ b).1]


end

end KLOS.Lsim

end
