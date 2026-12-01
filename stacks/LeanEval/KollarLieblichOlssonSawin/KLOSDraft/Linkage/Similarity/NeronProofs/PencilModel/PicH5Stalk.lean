module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH5StalkUnit

set_option maxSynthPendingDepth 3

/-!
# `PicH5Stalk`: the relation between `g(a, -b)` and `(a + u₀ b)^d` in the stalk of `W` at a point over
the generic point of the parameter line

On `Γ` the section `s₀ + t s₁` vanishes, so `φ a = -τ φ b` in `𝒪_{W,w}`, and `g(a,-b) = (-φ b)^d g(τ,1)`,
`a + u₀ b = (u₀ - τ) φ b`; the polynomials `g(t,1)` and `u₀ - t` are units of `𝒪_{W,w}` as
`w` lies over the generic point of `𝔸¹_K`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Stacks.Divisors Polynomial

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {Uo : (𝔸(PUnit.{u+1}; Spec (.of K))).Opens}

/-- Evaluating a polynomial in the coordinate `t` of the line at the stalk of `W`. -/
theorem stalk_polyAtCoord_eq (w : graphOver L s₀ s₁ gS Uo) {x : S}
    (hx : graphOverToS L s₀ s₁ gS Uo w = x) (P : K[X]) :
    ((graphOver L s₀ s₁ gS Uo).presheaf.germ ⊤ w trivial).hom
      ((graphOverToLine L s₀ s₁ gS Uo).appTop (polyAtCoord P)) =
    P.eval₂ ((stalkMapOfEq (graphOverToS L s₀ s₁ gS Uo) w x hx).comp (stalkAlg gS x)) (tauAt w) := by
  have h1 := appTop_polyAtCoord (gS := gS) (graphOverF L s₀ s₁ gS Uo) P
  have h2 : (graphOverToLine L s₀ s₁ gS Uo).appTop (polyAtCoord P) =
      P.eval₂ (algebraMapΓ (graphOverF L s₀ s₁ gS Uo ≫ lineToBase S ≫ gS))
        ((graphOverF L s₀ s₁ gS Uo).appTop (AffineSpace.coord S PUnit.unit)) := h1
  rw [h2, Polynomial.hom_eval₂]
  congr 1
  ext k
  simp only [RingHom.comp_apply]
  have h3 : algebraMapΓ (graphOverF L s₀ s₁ gS Uo ≫ lineToBase S ≫ gS) k =
      (graphOverToS L s₀ s₁ gS Uo).appTop (algebraMapΓ gS k) := by
    show algebraMapΓ (graphOverToS L s₀ s₁ gS Uo ≫ gS) k = _
    simp only [algebraMapΓ, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, RingHom.comp_apply]
  rw [h3]
  exact (stalkMapOfEq_germ (graphOverToS L s₀ s₁ gS Uo) w x hx (algebraMapΓ gS k)).symm

/-- **Stalk relation at a point of `W` over the generic point of the line.**  For a form `g`
homogeneous of degree `d` whose dehomogenisation `g(t, 1) ∈ K[t]` is nonzero, and `u₀ ∈ K`, the image
in `𝒪_{W,w}` of `g(a, -b)` is a unit multiple of the `d`-th power of the image of `a + u₀ b`.  No
hypothesis on `b` is needed (if `φ b = 0` both sides vanish); see `stalk_relation_ne_zero_iff`
for the non-degeneracy of `φ (a + u₀ b)`. -/
theorem stalk_relation_at_generic_line_point (w : graphOver L s₀ s₁ gS Uo)
    (hw : graphOverToLine L s₀ s₁ gS Uo w = genericPoint (Line K)) {x : S}
    (hx : graphOverToS L s₀ s₁ gS Uo w = x) (e : L.presheaf.stalk x) (he : IsStalkBasis L x e)
    (a b : S.presheaf.stalk x) (ha : (L.presheaf.Γgerm x).hom s₀ = a • e)
    (hb : (L.presheaf.Γgerm x).hom s₁ = b • e) (g : MvPolynomial (Fin 2) K) (d : ℕ)
    (hg : g.IsHomogeneous d) (u₀ : K)
    (hg0 : (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] g : K[X]) ≠ 0) :
    ∃ u : ((graphOver L s₀ s₁ gS Uo).presheaf.stalk w)ˣ,
      stalkMapOfEq (graphOverToS L s₀ s₁ gS Uo) w x hx
          (MvPolynomial.eval₂ (stalkAlg gS x) ![a, -b] g) =
        u * (stalkMapOfEq (graphOverToS L s₀ s₁ gS Uo) w x hx (a + stalkAlg gS x u₀ * b)) ^ d := by
  set φ := stalkMapOfEq (graphOverToS L s₀ s₁ gS Uo) w x hx with hφ
  set τ := tauAt (gS := gS) (Uo := Uo) w with hτ
  have hrel : φ a = -(τ * φ b) := by
    have := stalk_relation_aux w hx e he a b ha hb
    rw [← hφ, ← hτ] at this
    exact eq_neg_of_add_eq_zero_left this
  have hunit : ∀ P : K[X], P ≠ 0 → IsUnit (P.eval₂ (φ.comp (stalkAlg gS x)) τ) := by
    intro P hP
    rw [← hφ, ← hτ] at *
    rw [← stalk_polyAtCoord_eq w hx P]
    exact isUnit_stalk_polyAtCoord w hw hP
  have hU1 := hunit _ hg0
  have hQ0 : (Polynomial.C u₀ - Polynomial.X : K[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff 1) h
    simp at this
  have hU2 := hunit _ hQ0
  have e1 : (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] g : K[X]).eval₂
      (φ.comp (stalkAlg gS x)) τ = MvPolynomial.eval₂ (φ.comp (stalkAlg gS x)) ![τ, 1] g := by
    have := MvPolynomial.hom_eval₂ g (Polynomial.C : K →+* K[X])
      (Polynomial.eval₂RingHom (φ.comp (stalkAlg gS x)) τ) ![Polynomial.X, 1]
    simp only [Polynomial.coe_eval₂RingHom] at this
    rw [this]
    congr 1
    · ext k; simp
    · funext i; fin_cases i <;> simp
  have e2 : (Polynomial.C u₀ - Polynomial.X : K[X]).eval₂ (φ.comp (stalkAlg gS x)) τ =
      φ (stalkAlg gS x u₀) - τ := by simp
  have e3 : φ (MvPolynomial.eval₂ (stalkAlg gS x) ![a, -b] g) =
      (-(φ b)) ^ d * MvPolynomial.eval₂ (φ.comp (stalkAlg gS x)) ![τ, 1] g := by
    rw [MvPolynomial.hom_eval₂]
    have hv : (fun i => φ (![a, -b] i)) = fun i => (-(φ b)) * ![τ, 1] i := by
      funext i; fin_cases i
      · show φ a = (-(φ b)) * τ
        rw [hrel]; ring
      · show φ (-b) = (-(φ b)) * 1
        rw [map_neg]; ring
    rw [hv]
    exact eval₂_smul_of_isHomogeneous _ g d hg _ _
  have e4 : φ (a + stalkAlg gS x u₀ * b) = (φ (stalkAlg gS x u₀) - τ) * φ b := by
    rw [map_add, map_mul, hrel]; ring
  rw [e1] at hU1
  rw [e2] at hU2
  obtain ⟨v₁, hv₁⟩ := hU1
  obtain ⟨v₂, hv₂⟩ := hU2
  refine ⟨(-1) ^ d * v₁ * (v₂⁻¹) ^ d, ?_⟩
  rw [e3, e4, mul_pow, ← hv₁, ← hv₂]
  have hv2 : (((v₂⁻¹ ^ d : ((graphOver L s₀ s₁ gS Uo).presheaf.stalk w)ˣ)) :
      (graphOver L s₀ s₁ gS Uo).presheaf.stalk w) * ((v₂ ^ d : ((graphOver L s₀ s₁ gS Uo).presheaf.stalk w)ˣ) :
      (graphOver L s₀ s₁ gS Uo).presheaf.stalk w) = 1 := by
    rw [← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
  simp only [Units.val_pow_eq_pow_val] at hv2
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [neg_pow]
  linear_combination (-((-1) ^ d * (v₁ : _) * φ b ^ d)) * hv2

/-- **Non-degeneracy**: `φ (a + u₀ b)` is a unit multiple of `φ b`, so it is nonzero iff `φ b` is. -/
theorem stalk_add_eq_unit_mul (w : graphOver L s₀ s₁ gS Uo)
    (hw : graphOverToLine L s₀ s₁ gS Uo w = genericPoint (Line K)) {x : S}
    (hx : graphOverToS L s₀ s₁ gS Uo w = x) (e : L.presheaf.stalk x) (he : IsStalkBasis L x e)
    (a b : S.presheaf.stalk x) (ha : (L.presheaf.Γgerm x).hom s₀ = a • e)
    (hb : (L.presheaf.Γgerm x).hom s₁ = b • e) (u₀ : K) :
    ∃ v : ((graphOver L s₀ s₁ gS Uo).presheaf.stalk w)ˣ,
      stalkMapOfEq (graphOverToS L s₀ s₁ gS Uo) w x hx (a + stalkAlg gS x u₀ * b) =
        v * stalkMapOfEq (graphOverToS L s₀ s₁ gS Uo) w x hx b := by
  set φ := stalkMapOfEq (graphOverToS L s₀ s₁ gS Uo) w x hx with hφ
  set τ := tauAt (gS := gS) (Uo := Uo) w with hτ
  have hrel : φ a = -(τ * φ b) := by
    have := stalk_relation_aux w hx e he a b ha hb
    rw [← hφ, ← hτ] at this
    exact eq_neg_of_add_eq_zero_left this
  have hQ0 : (Polynomial.C u₀ - Polynomial.X : K[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff 1) h
    simp at this
  have hU2 : IsUnit ((Polynomial.C u₀ - Polynomial.X : K[X]).eval₂ (φ.comp (stalkAlg gS x)) τ) := by
    rw [← hφ, ← hτ] at *
    rw [← stalk_polyAtCoord_eq w hx]
    exact isUnit_stalk_polyAtCoord w hw hQ0
  have e2 : (Polynomial.C u₀ - Polynomial.X : K[X]).eval₂ (φ.comp (stalkAlg gS x)) τ =
      φ (stalkAlg gS x u₀) - τ := by simp
  rw [e2] at hU2
  obtain ⟨v₂, hv₂⟩ := hU2
  refine ⟨v₂, ?_⟩
  rw [hv₂, map_add, map_mul, hrel]; ring

theorem stalk_add_ne_zero_iff (w : graphOver L s₀ s₁ gS Uo)
    (hw : graphOverToLine L s₀ s₁ gS Uo w = genericPoint (Line K)) {x : S}
    (hx : graphOverToS L s₀ s₁ gS Uo w = x) (e : L.presheaf.stalk x) (he : IsStalkBasis L x e)
    (a b : S.presheaf.stalk x) (ha : (L.presheaf.Γgerm x).hom s₀ = a • e)
    (hb : (L.presheaf.Γgerm x).hom s₁ = b • e) (u₀ : K) :
    stalkMapOfEq (graphOverToS L s₀ s₁ gS Uo) w x hx (a + stalkAlg gS x u₀ * b) ≠ 0 ↔
      stalkMapOfEq (graphOverToS L s₀ s₁ gS Uo) w x hx b ≠ 0 := by
  obtain ⟨v, hv⟩ := stalk_add_eq_unit_mul w hw hx e he a b ha hb u₀
  rw [hv]
  rw [Ne, Ne, Units.mul_right_eq_zero]

end KLOS.Lsim

end
