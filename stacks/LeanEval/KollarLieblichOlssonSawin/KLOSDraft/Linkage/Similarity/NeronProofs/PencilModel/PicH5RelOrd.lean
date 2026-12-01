module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH5RelLoc
public import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.Local
public import StacksFrontier.AlgebraicGeometry.MeromorphicConstant.OrderUnit
public import StacksFrontier.RingTheory.DiscreteValuationRing.TFAE
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion

set_option maxSynthPendingDepth 3

/-!
# `PicH5RelOrd`: orders of vanishing of stalk elements at codimension-one points
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Order

universe u

namespace KLOS.Lsim

section Ord

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S]

theorem eq_of_specializes_of_coheight_eq_one {x y : S} (h : x ⤳ y) (hx : coheight x = 1)
    (hy : coheight y = 1) : x = y := by
  by_contra hne
  have hlt : y < x := lt_of_le_not_ge h (fun h' => hne (Specializes.antisymm h h').eq)
  have h1 := Order.coheight_add_one_le hlt
  rw [hx, hy] at h1
  exact absurd h1 (by decide)

/-- A closed irreducible set with a minimal point `y` of codimension one meets the codimension-one
points only in `y`. -/
theorem eq_of_mem_of_isMinPt {T : Set S} (hT : IsClosed T) (hirr : IsIrreducible T) {y : S}
    (hy : IsMinPt T y) (hyc : coheight y = 1) {x : S} (hx : x ∈ T) (hxc : coheight x = 1) :
    x = y := by
  have hgen := hirr.isGenericPoint_genericPoint_closure
  rw [hT.closure_eq] at hgen
  have hξT : hirr.genericPoint ∈ T := hgen.mem
  have hξy : hirr.genericPoint ⤳ y := by
    rw [specializes_iff_mem_closure, hgen.def]; exact hy.1
  have h1 := hy.2 _ hξT hξy
  have hxy : y ⤳ x := by
    rw [specializes_iff_mem_closure, ← h1, hgen.def]; exact hx
  exact (eq_of_specializes_of_coheight_eq_one hxy hyc hxc).symm

/-- A regular local ring of dimension one (the stalk at a codimension-one point of a scheme whose
local ring there is regular) is a discrete valuation ring. -/
theorem isDVR_stalk_of_regular {x : S} (hx : coheight x = 1)
    (hreg : IsRegularLocalRing (S.presheaf.stalk x)) : IsDiscreteValuationRing (S.presheaf.stalk x) := by
  have hdim : ringKrullDim (S.presheaf.stalk x) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, hx]; rfl
  have h3 : IsRegularLocalRing (S.presheaf.stalk x) ∧ ringKrullDim (S.presheaf.stalk x) = 1 :=
    ⟨hreg, hdim⟩
  obtain ⟨_, h⟩ := ((Stacks.DiscreteValuationRing.Criteria.solution (S.presheaf.stalk x)).out 3 1).mp h3
  exact h

theorem ord_stf_of_isUnit {x : S} (hx : coheight x = 1) {r : S.presheaf.stalk x} (hr : IsUnit r) :
    S.ord (stalkToFunctionField x r) x = 0 :=
  Scheme.ord_algebraMap_of_isUnit hx hr

theorem ord_stf_nonneg {x : S} (hx : coheight x = 1) [IsDiscreteValuationRing (S.presheaf.stalk x)]
    {r : S.presheaf.stalk x} (hr : r ≠ 0) : 0 ≤ S.ord (stalkToFunctionField x r) x :=
  Stacks.BombieriStepanov.ord_algebraMap_nonneg hx hr

theorem one_le_ord_stf {x : S} (hx : coheight x = 1) [IsDiscreteValuationRing (S.presheaf.stalk x)]
    {r : S.presheaf.stalk x} (hr : r ≠ 0) (hm : r ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x)) :
    1 ≤ S.ord (stalkToFunctionField x r) x :=
  Stacks.BombieriStepanov.one_le_ord_algebraMap hx hr hm

theorem ord_pow_nat {f : S.functionField} (hf : f ≠ 0) (n : ℕ) (x : S) :
    S.ord (f ^ n) x = n * S.ord f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero _ hf) hf, ih]
    push_cast; ring

/-- The order of the ratio `f = N / D ^ d` at `x`. -/
theorem ord_ratio_eq {f : S.functionField} (hf : f ≠ 0) {x : S} {d : ℕ}
    {N D : S.presheaf.stalk x} (hD : stalkToFunctionField x D ≠ 0)
    (h : stalkToFunctionField x N = f * stalkToFunctionField x D ^ d) :
    S.ord f x = S.ord (stalkToFunctionField x N) x - d * S.ord (stalkToFunctionField x D) x := by
  rw [h, Scheme.ord_mul hf (pow_ne_zero _ hD), ord_pow_nat hD]
  ring

end Ord

section Pullback

variable {W S : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsIntegral S]

/-- If `f · D^d = N` in the function field of `S` (`N, D` germs at `φ w`) and the pullbacks of `N`,
`D` to `𝒪_{W,w}` satisfy `N = u D^d` for a unit `u`, then `φ^* f` is a unit multiple, hence has order
`0` at the codimension-one point `w`. -/
theorem ord_dffm_eq_zero (φ : W ⟶ S) [IsDominant φ] (w : W) (hw : coheight w = 1)
    (f : S.functionField) (N D : S.presheaf.stalk (φ.base w)) (d : ℕ)
    (hD : stalkToFunctionField (φ.base w) D ≠ 0)
    (h : stalkToFunctionField (φ.base w) N = f * stalkToFunctionField (φ.base w) D ^ d)
    (u : (W.presheaf.stalk w)ˣ)
    (hu : (φ.stalkMap w).hom N = u * ((φ.stalkMap w).hom D) ^ d) :
    W.ord (dominantFunctionFieldMap φ f) w = 0 := by
  have hN := Stacks.Chow.dominantFunctionFieldMap_algebraMap φ w N
  have hD' := Stacks.Chow.dominantFunctionFieldMap_algebraMap φ w D
  have hDne : (stalkToFunctionField w ((φ.stalkMap w).hom D) : W.functionField) ≠ 0 := by
    have : dominantFunctionFieldMap φ (stalkToFunctionField (φ.base w) D) ≠ 0 :=
      (map_ne_zero _).2 hD
    intro h0
    apply this
    exact hD'.trans h0
  have hkey : dominantFunctionFieldMap φ f = algebraMap (W.presheaf.stalk w) W.functionField u := by
    have h1 : algebraMap (W.presheaf.stalk w) W.functionField ((φ.stalkMap w).hom N) =
        dominantFunctionFieldMap φ f * (algebraMap (W.presheaf.stalk w) W.functionField
          ((φ.stalkMap w).hom D)) ^ d := by
      rw [← hN]
      change dominantFunctionFieldMap φ (stalkToFunctionField (φ.base w) N) = _
      rw [h, map_mul, map_pow]
      congr 2
    rw [hu, map_mul, map_pow] at h1
    have h2 : (algebraMap (W.presheaf.stalk w) W.functionField ((φ.stalkMap w).hom D)) ^ d ≠ 0 :=
      pow_ne_zero _ hDne
    exact (mul_right_cancel₀ h2 h1).symm
  rw [hkey]
  exact Scheme.ord_algebraMap_of_isUnit hw u.isUnit

end Pullback

section Indep

open Stacks.Divisors

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {K : Type u} [Field K]
  {gS : S ⟶ Spec (.of K)} {L : S.Modules}
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] {s₀ s₁ : Γ(L, ⊤)}

/-- The order of vanishing of the coordinate `a + u₀ b` of the pencil section `s_{u₀}` does not
depend on the stalk basis. -/
theorem ordD_indep {x : S} (hx : coheight x = 1) (u₀ : K) {e e' : L.presheaf.stalk x}
    (he : IsStalkBasis L x e) (he' : IsStalkBasis L x e') {a b a' b' : S.presheaf.stalk x}
    (ha : (L.presheaf.Γgerm x).hom s₀ = a • e) (hb : (L.presheaf.Γgerm x).hom s₁ = b • e)
    (ha' : (L.presheaf.Γgerm x).hom s₀ = a' • e') (hb' : (L.presheaf.Γgerm x).hom s₁ = b' • e')
    (hD' : stalkToFunctionField x (a' + stalkAlg gS x u₀ * b') ≠ 0) :
    S.ord (stalkToFunctionField x (a + stalkAlg gS x u₀ * b)) x =
      S.ord (stalkToFunctionField x (a' + stalkAlg gS x u₀ * b')) x := by
  obtain ⟨u, hu, hue⟩ := exists_isUnit_smul_eq he he'
  have hA : a = a' * u := by
    refine he.injective ?_
    show a • e = (a' * u) • e
    rw [← ha, ha', hue, smul_smul]
  have hB : b = b' * u := by
    refine he.injective ?_
    show b • e = (b' * u) • e
    rw [← hb, hb', hue, smul_smul]
  have h1 : a + stalkAlg gS x u₀ * b = (a' + stalkAlg gS x u₀ * b') * u := by
    rw [hA, hB]; ring
  have hu0 : stalkToFunctionField x u ≠ 0 := (hu.map (stalkToFunctionField x)).ne_zero
  rw [h1, map_mul, Scheme.ord_mul hD' hu0, ord_stf_of_isUnit hx hu, add_zero]

end Indep

end KLOS.Lsim
