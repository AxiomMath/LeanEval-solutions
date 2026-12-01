module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Hensel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Indep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.FieldsAux

set_option maxSynthPendingDepth 3

/-!
# Pencils through a general point: `k(t)` is algebraically closed in `F` (node N2)

`F` is a field extension of `k` (algebraically closed, characteristic `0`) that is finite over
`K = k(x,y)`, `x, y` algebraically independent (`F = k(X)`, `X → ℙ²` generically finite).
For a point `p = (a,b)` outside a proper closed subset `V(d)` of `𝔸²`, put `u = x - a`,
`v = y - b`, `t = v/u` (the slope of the line through `p` and `(x,y)`): then `k(t)` is
algebraically closed in `F`.

Proof (book 10.1.13 via Hensel, no blow-up): `F = K(θ)` with `θ` integral over `R = k[x,y]` and
minimal polynomial `g ∈ R[T]` (`R` is integrally closed); `g` is separable over `K`
(char `0`), so `A g + B g' = d ∈ R∖0` for some `A, B ∈ R[T]`.  If `d(a,b) ≠ 0` the reduction
`g(a,b,T) ∈ k[T]` is squarefree, and has a root `r ∈ k` (`k = k̄`), which is simple.  Write
`E = k(t)`: then `R ⊆ E[u]` (`x = u + a`, `y = t u + b`), `g ∈ E[u][T]` and
`algebraicClosure_eq_bot_of_simple_root` (Hensel in `E⟦u⟧`) applies.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Bertini.Jouanolou

variable {k : Type u} [Field k]

/-- **Node N2.** See the module docstring. -/
theorem exists_pencil_algebraicClosure_eq_bot [IsAlgClosed k] [CharZero k]
    {F : Type u} [Field F] [Algebra k F] (x y : F) (hxy : AlgebraicIndependent k ![x, y])
    [FiniteDimensional (IntermediateField.adjoin k {x, y}) F] :
    ∃ d : MvPolynomial (Fin 2) k, d ≠ 0 ∧ ∀ a b : k, MvPolynomial.eval ![a, b] d ≠ 0 →
      ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F],
        algebraMap (RatFunc k) F RatFunc.X * (x - algebraMap k F a) = y - algebraMap k F b →
        algebraicClosure (RatFunc k) F = ⊥ := by
  classical
  have hinj : Function.Injective
      (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) k →ₐ[k] F) := hxy
  have hrange : Set.range ![x, y] = {x, y} := by
    ext z; simp [Fin.exists_fin_two, eq_comm]; tauto
  have hK : IntermediateField.adjoin k (Set.range ![x, y]) = IntermediateField.adjoin k {x, y} := by
    rw [hrange]
  haveI hfin : FiniteDimensional (IntermediateField.adjoin k (Set.range ![x, y])) F := by
    rw [hK]; infer_instance
  let e := hxy.aevalEquivField
  have he := aevalEquivField_algebraMap hxy
  letI algAF : Algebra (MvPolynomial (Fin 2) k) F :=
    (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) k →ₐ[k] F).toRingHom.toAlgebra
  letI algLF : Algebra (FractionRing (MvPolynomial (Fin 2) k)) F :=
    ((algebraMap (IntermediateField.adjoin k (Set.range ![x, y])) F).comp
      e.toRingEquiv.toRingHom).toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) F :=
    IsScalarTower.of_algebraMap_eq (fun a => (he a).symm)
  haveI : FiniteDimensional (FractionRing (MvPolynomial (Fin 2) k)) F :=
    Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) (by
      ext z
      show (algebraMap (IntermediateField.adjoin k (Set.range ![x, y])) F) (e (e.symm z)) = _
      rw [AlgEquiv.apply_symm_apply]; rfl)
  haveI : CharZero (FractionRing (MvPolynomial (Fin 2) k)) :=
    charZero_of_injective_algebraMap (algebraMap k (FractionRing (MvPolynomial (Fin 2) k))).injective
  haveI : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin 2) k)) F :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨θ, hθtop, g, p, q, d, hd0, hgm, hgθ, hgmap, hbez⟩ :=
    exists_primitive_integral_bezout (A := MvPolynomial (Fin 2) k)
      (L := FractionRing (MvPolynomial (Fin 2) k)) (F := F)
  refine ⟨d, hd0, fun a b hab => ?_⟩
  intro Ealg Etow hrel
  have htr : Transcendental k (RatFunc.X : RatFunc k) := RatFunc.transcendental_X
  set σ := shiftHom a b (RatFunc.X : RatFunc k) with hσdef
  have hσ : Function.Injective σ := shiftHom_injective a b _ htr
  let σ' : MvPolynomial (Fin 2) k →+* FractionRing (PowerSeries (RatFunc k)) :=
    (algebraMap (PowerSeries (RatFunc k)) _).comp σ.toRingHom
  have hσ' : Function.Injective σ' := (IsFractionRing.injective (PowerSeries (RatFunc k))
    (FractionRing (PowerSeries (RatFunc k)))).comp hσ
  let ψ : FractionRing (MvPolynomial (Fin 2) k) →+* FractionRing (PowerSeries (RatFunc k)) :=
    IsFractionRing.lift hσ'
  have hψ : ∀ a, ψ (algebraMap _ _ a) = σ' a := fun a => IsFractionRing.lift_algebraMap hσ' a
  have hint : IsIntegral (FractionRing (MvPolynomial (Fin 2) k)) θ := .of_finite _ θ
  have hgdeg : 0 < g.natDegree := by
    have := minpoly.natDegree_pos hint
    rw [← hgmap, hgm.natDegree_map] at this
    exact this
  obtain ⟨α, hα⟩ := exists_root_shiftHom g p q d hgm hgdeg hbez a b hab (RatFunc.X : RatFunc k)
  have hρ : Polynomial.eval₂ ψ (algebraMap (PowerSeries (RatFunc k))
      (FractionRing (PowerSeries (RatFunc k))) α) (minpoly (FractionRing (MvPolynomial (Fin 2) k)) θ) = 0 := by
    rw [← hgmap, Polynomial.eval₂_map]
    have hcomp : ψ.comp (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))) = σ' :=
      RingHom.ext hψ
    rw [hcomp]
    have h1 := Polynomial.hom_eval₂ g σ.toRingHom
      (algebraMap (PowerSeries (RatFunc k)) (FractionRing (PowerSeries (RatFunc k)))) α
    have h2 : Polynomial.eval₂ σ.toRingHom α g = 0 := by
      rw [← Polynomial.eval_map]; exact hα
    rw [h2, map_zero] at h1
    exact h1.symm
  have hX0 : (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin 2) k) ≠ 0 := by
    intro h
    have : σ (MvPolynomial.X 0 - MvPolynomial.C a) = PowerSeries.X := by
      simp [hσdef, shiftHom, algebraMap_powerSeries]
    rw [h, map_zero] at this
    exact PowerSeries.X_ne_zero this.symm
  have hι : ∀ P : MvPolynomial (Fin 2) k, algebraMap (MvPolynomial (Fin 2) k) F P =
      MvPolynomial.aeval ![x, y] P := fun _ => rfl
  have hxa : x - algebraMap k F a ≠ 0 := by
    have := hinj.ne hX0
    rw [map_zero] at this
    simpa using this
  set τ : FractionRing (MvPolynomial (Fin 2) k) :=
    algebraMap _ _ (MvPolynomial.X 1 - MvPolynomial.C b : MvPolynomial (Fin 2) k) /
      algebraMap _ _ (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin 2) k) with hτ
  have hσ0 : σ (MvPolynomial.X 0 - MvPolynomial.C a) = PowerSeries.X := by
    simp [hσdef, shiftHom, algebraMap_powerSeries]
  have hσ1 : σ (MvPolynomial.X 1 - MvPolynomial.C b) =
      PowerSeries.C (RatFunc.X : RatFunc k) * PowerSeries.X := by
    simp [hσdef, shiftHom, algebraMap_powerSeries]
  have hkA : ∀ c : k, algebraMap k (FractionRing (MvPolynomial (Fin 2) k)) c =
      algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
        (MvPolynomial.C c) := fun c => by
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) c]
    rfl
  have hcompat := exists_lift_ratFunc
    (algebraMap k (FractionRing (MvPolynomial (Fin 2) k))) (algebraMap _ F)
    (algebraMap (RatFunc k) F) ψ (algebraMap (RatFunc k) (FractionRing (PowerSeries (RatFunc k)))) τ
    (fun c => by
      rw [hkA, ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin 2) k)
        (FractionRing (MvPolynomial (Fin 2) k)) F, hι, MvPolynomial.aeval_C,
        ← IsScalarTower.algebraMap_apply k (RatFunc k) F])
    (fun c => by
      rw [hkA, hψ]
      show algebraMap (PowerSeries (RatFunc k)) _ (σ (MvPolynomial.C c)) = _
      have : σ (MvPolynomial.C c) = PowerSeries.C (algebraMap k (RatFunc k) c) := by
        rw [← algebraMap_powerSeries]; exact σ.commutes c
      rw [this]; rfl)
    (by
      rw [hτ, map_div₀, ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin 2) k)
        (FractionRing (MvPolynomial (Fin 2) k)) F, ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin 2) k)
        (FractionRing (MvPolynomial (Fin 2) k)) F, hι, hι]
      simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact div_eq_of_eq_mul hxa hrel.symm)
    (by
      rw [hτ, map_div₀, hψ, hψ]
      show algebraMap (PowerSeries (RatFunc k)) _ (σ _) / algebraMap (PowerSeries (RatFunc k)) _ (σ _) = _
      rw [hσ0, hσ1]
      refine div_eq_of_eq_mul ?_ (by rw [map_mul]; rfl)
      exact (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries (RatFunc k))
        (FractionRing (PowerSeries (RatFunc k))))).mpr PowerSeries.X_ne_zero)
  exact algebraicClosure_eq_bot_of_root ψ θ hθtop hint _ hρ hcompat