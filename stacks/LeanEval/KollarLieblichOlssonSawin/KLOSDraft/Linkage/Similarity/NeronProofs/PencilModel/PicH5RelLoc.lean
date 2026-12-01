module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder
public import StacksFrontier.AlgebraicGeometry.Chow.ChernComponent.Trivialization

set_option maxSynthPendingDepth 3

/-!
# `PicH5RelLoc`: the ratio `g(s₀,-s₁)/s_{u₀}^d` as a rational function with a stalkwise characterisation
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules Stacks.Divisors

open scoped Stacks.ModuleStalk

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} [IsIntegral S] {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)}

theorem stf_stalkAlg (x : S) (r : K) :
    stalkToFunctionField x (stalkAlg gS x r) =
      stalkToFunctionField (genericPoint S) (stalkAlg gS (genericPoint S) r) := by
  unfold stalkAlg stalkToFunctionField
  simp only [RingHom.comp_apply]
  have h1 := TopCat.Presheaf.germ_stalkSpecializes_apply S.presheaf (U := ⊤) (y := x) trivial
    (genericPoint_specializes x) (algebraMapΓ gS r)
  have h2 := TopCat.Presheaf.germ_stalkSpecializes_apply S.presheaf (U := ⊤)
    (y := genericPoint S) trivial (genericPoint_specializes (genericPoint S)) (algebraMapΓ gS r)
  exact h1.trans h2.symm

/-- The image in the generic stalk of the germs: a basis at `x` specializes to a basis at the generic
point with coordinates the images of `a, b`. -/
theorem exists_generic_basis (x : S) (e : L.presheaf.stalk x) (he : IsStalkBasis L x e)
    (a b : S.presheaf.stalk x) (ha : (L.presheaf.Γgerm x).hom s₀ = a • e)
    (hb : (L.presheaf.Γgerm x).hom s₁ = b • e) :
    ∃ e' : L.presheaf.stalk (genericPoint S), IsStalkBasis L (genericPoint S) e' ∧
      (L.presheaf.Γgerm (genericPoint S)).hom s₀ = stalkToFunctionField x a • e' ∧
      (L.presheaf.Γgerm (genericPoint S)).hom s₁ = stalkToFunctionField x b • e' := by
  have hL : IsTrivializedNear L x := isTrivializedNear_of_isInvertible L x
  refine ⟨toGenericStalk L x e, he.toGenericStalk hL, ?_, ?_⟩
  · have h := toGenericStalk_germ (L := L) (W := ⊤) (x := x) trivial trivial s₀
    have h' : (L.presheaf.Γgerm (genericPoint S)).hom s₀ =
        toGenericStalk L x ((L.presheaf.Γgerm x).hom s₀) := h.symm
    rw [h', ha, toGenericStalk_smul]
    rfl
  · have h := toGenericStalk_germ (L := L) (W := ⊤) (x := x) trivial trivial s₁
    have h' : (L.presheaf.Γgerm (genericPoint S)).hom s₁ =
        toGenericStalk L x ((L.presheaf.Γgerm x).hom s₁) := h.symm
    rw [h', hb, toGenericStalk_smul]
    rfl

/-- Cross-multiplication for two coordinate systems differing by a scalar. -/
theorem cross_mul {R : Type*} [CommRing R] (φ : K →+* R) {g : MvPolynomial (Fin 2) K} {d : ℕ}
    (hg : g.IsHomogeneous d) (u₀ : K) (A₁ B₁ A₂ B₂ c : R) (hA : A₁ = c * A₂) (hB : B₁ = c * B₂) :
    MvPolynomial.eval₂ φ ![A₁, -B₁] g * (A₂ + φ u₀ * B₂) ^ d =
      MvPolynomial.eval₂ φ ![A₂, -B₂] g * (A₁ + φ u₀ * B₁) ^ d := by
  have hv : (![A₁, -B₁] : Fin 2 → R) = fun i => c * ![A₂, -B₂] i := by
    funext i; fin_cases i
    · simp [hA]
    · simp [hB]
  rw [hv, eval₂_smul_of_isHomogeneous φ g d hg]
  have h : A₁ + φ u₀ * B₁ = c * (A₂ + φ u₀ * B₂) := by rw [hA, hB]; ring
  rw [h, mul_pow]
  ring

theorem stf_generic (r : S.presheaf.stalk (genericPoint S)) :
    stalkToFunctionField (genericPoint S) r = r := by
  simp [stalkToFunctionField]

/-- The germ of the pencil section `s₀ + u s₁` in a stalk basis. -/
theorem germ_pencilSec (x : S) (e : L.presheaf.stalk x) (a b : S.presheaf.stalk x)
    (ha : (L.presheaf.Γgerm x).hom s₀ = a • e) (hb : (L.presheaf.Γgerm x).hom s₁ = b • e) (u : K) :
    (L.presheaf.Γgerm x).hom (pencilSec L s₀ s₁ u gS) = (a + stalkAlg gS x u * b) • e := by
  unfold pencilSec
  rw [map_add, ha, Stacks.ModuleStalk.Γgerm_smul, hb, smul_smul, add_smul]
  rfl

theorem stf_eval₂ (x : S) (a b : S.presheaf.stalk x) (g : MvPolynomial (Fin 2) K) :
    stalkToFunctionField x (MvPolynomial.eval₂ (stalkAlg gS x) ![a, -b] g) =
      MvPolynomial.eval₂ (stalkAlg gS (genericPoint S))
        ![stalkToFunctionField x a, -stalkToFunctionField x b] g := by
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (stalkToFunctionField x).comp (stalkAlg gS x) = stalkAlg gS (genericPoint S) := by
    refine RingHom.ext fun r => ?_
    rw [RingHom.comp_apply, stf_stalkAlg, stf_generic]
  rw [hcomp]
  congr 1
  funext i; fin_cases i <;> simp

theorem exists_ratio_fn_loc {d : ℕ} {g : MvPolynomial (Fin 2) K} (hg : g.IsHomogeneous d) (u₀ : K)
    (hN : genericPoint S ∉ pencilFormZero L s₀ s₁ gS g)
    (hD : genericPoint S ∉ zeroSetOf L (pencilSec L s₀ s₁ u₀ gS)) :
    ∃ f : S.functionField, f ≠ 0 ∧ ∀ (x : S) (e : L.presheaf.stalk x), IsStalkBasis L x e →
      ∀ a b : S.presheaf.stalk x, (L.presheaf.Γgerm x).hom s₀ = a • e →
      (L.presheaf.Γgerm x).hom s₁ = b • e →
      stalkToFunctionField x (a + stalkAlg gS x u₀ * b) ≠ 0 ∧
      stalkToFunctionField x (MvPolynomial.eval₂ (stalkAlg gS x) ![a, -b] g) =
        f * stalkToFunctionField x (a + stalkAlg gS x u₀ * b) ^ d := by
  obtain ⟨e₀, a₀, b₀, he₀, ha₀, hb₀⟩ := exists_stalkBasis_data s₀ s₁ (genericPoint S)
  have hN' := hN
  rw [mem_pencilFormZero_iff s₀ s₁ _ e₀ he₀ a₀ b₀ ha₀ hb₀ g d hg] at hN'
  have hD' := hD
  rw [mem_zeroSetOf_iff_of_basis _ _ e₀ he₀ _ (germ_pencilSec _ e₀ a₀ b₀ ha₀ hb₀ u₀)] at hD'
  have hNu := IsLocalRing.notMem_maximalIdeal.mp hN'
  have hDu := IsLocalRing.notMem_maximalIdeal.mp hD'
  have hN0 : (MvPolynomial.eval₂ (stalkAlg gS (genericPoint S)) ![a₀, -b₀] g :
      S.functionField) ≠ 0 := hNu.ne_zero
  have hD0 : (a₀ + stalkAlg gS (genericPoint S) u₀ * b₀ : S.functionField) ≠ 0 := hDu.ne_zero
  refine ⟨MvPolynomial.eval₂ (stalkAlg gS (genericPoint S)) ![a₀, -b₀] g /
    (a₀ + stalkAlg gS (genericPoint S) u₀ * b₀) ^ d, div_ne_zero hN0 (pow_ne_zero _ hD0), ?_⟩
  intro x e he a b ha hb
  obtain ⟨e', he', h0', h1'⟩ := exists_generic_basis x e he a b ha hb
  obtain ⟨u, hu, hue⟩ := exists_isUnit_smul_eq he₀ he'
  have hA : a₀ = u * stalkToFunctionField x a := by
    refine he₀.injective ?_
    show a₀ • e₀ = (u * stalkToFunctionField x a) • e₀
    rw [← ha₀, h0', hue, smul_smul, mul_comm]
  have hB : b₀ = u * stalkToFunctionField x b := by
    refine he₀.injective ?_
    show b₀ • e₀ = (u * stalkToFunctionField x b) • e₀
    rw [← hb₀, h1', hue, smul_smul, mul_comm]
  have key := cross_mul (stalkAlg gS (genericPoint S)) hg u₀ a₀ b₀ (stalkToFunctionField x a)
    (stalkToFunctionField x b) u hA hB
  have hmap : stalkToFunctionField x (a + stalkAlg gS x u₀ * b) =
      stalkToFunctionField x a + stalkAlg gS (genericPoint S) u₀ * stalkToFunctionField x b := by
    rw [map_add, map_mul, ← stf_generic (stalkAlg gS (genericPoint S) u₀), ← stf_stalkAlg]
  rw [stf_eval₂, hmap]
  have hDx : (stalkToFunctionField x a + stalkAlg gS (genericPoint S) u₀ * stalkToFunctionField x b :
      S.functionField) ≠ 0 := by
    intro h0
    apply hD0
    have h1 : (a₀ + stalkAlg gS (genericPoint S) u₀ * b₀ : S.functionField) =
        u * (stalkToFunctionField x a + stalkAlg gS (genericPoint S) u₀ * stalkToFunctionField x b) := by
      rw [hA, hB]; ring
    rw [h1, h0, mul_zero]
  refine ⟨hDx, ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hD0)]
  exact key.symm

end KLOS.Lsim

end
