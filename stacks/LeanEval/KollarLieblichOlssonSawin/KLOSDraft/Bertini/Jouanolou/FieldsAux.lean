module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Indep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Hensel

set_option maxSynthPendingDepth 3

/-!
# Field-theoretic data for the Jouanolou pencil argument

`L = Frac A` (`A` an integrally closed domain), `F/L` finite separable: there is a primitive
element `θ` of `F/L`, integral over `A`, with minimal polynomial `g ∈ A[T]` over `A` (monic), and
a Bézout relation `p g + q g' = d` in `A[T]` with `0 ≠ d ∈ A`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Bertini.Jouanolou

theorem exists_primitive_integral_bezout
    {A L F : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field L] [Algebra A L]
    [IsFractionRing A L] [Field F] [Algebra A F] [Algebra L F] [IsScalarTower A L F]
    [FiniteDimensional L F] [Algebra.IsSeparable L F] :
    ∃ θ : F, IntermediateField.adjoin L {θ} = ⊤ ∧ ∃ (g p q : A[X]) (d : A), d ≠ 0 ∧ g.Monic ∧
      aeval θ g = 0 ∧ g.map (algebraMap A L) = minpoly L θ ∧ p * g + q * derivative g = C d := by
  obtain ⟨θ0, hθ0⟩ := Field.exists_primitive_element L F
  have halg : IsAlgebraic A θ0 :=
    (IsFractionRing.isAlgebraic_iff A L F).mpr (Algebra.IsAlgebraic.isAlgebraic θ0)
  obtain ⟨c, hc0, hcint⟩ := halg.exists_integral_multiple
  set θ : F := c • θ0 with hθ
  have hcL : algebraMap A L c ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A L)]; exact hc0
  have hθtop : IntermediateField.adjoin L {θ} = ⊤ := by
    rw [eq_top_iff, ← hθ0, IntermediateField.adjoin_simple_le_iff]
    have hθm : θ ∈ IntermediateField.adjoin L {θ} := IntermediateField.mem_adjoin_simple_self L θ
    have hcm : algebraMap L F (algebraMap A L c)⁻¹ ∈ IntermediateField.adjoin L {θ} :=
      IntermediateField.algebraMap_mem _ _
    have : θ0 = algebraMap L F (algebraMap A L c)⁻¹ * θ := by
      rw [hθ, Algebra.smul_def, ← mul_assoc, IsScalarTower.algebraMap_apply A L F c, ← map_mul,
        inv_mul_cancel₀ hcL, map_one, one_mul]
    rw [this]; exact mul_mem hcm hθm
  refine ⟨θ, hθtop, ?_⟩
  have hmin : (minpoly A θ).map (algebraMap A L) = minpoly L θ :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' L hcint).symm
  have hsep : (minpoly L θ).Separable := Algebra.IsSeparable.isSeparable L θ
  obtain ⟨u, v, huv⟩ := hsep
  obtain ⟨b1, hb1, hu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) u
  obtain ⟨b2, hb2, hv⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) v
  set u' := IsLocalization.integerNormalization (nonZeroDivisors A) u
  set v' := IsLocalization.integerNormalization (nonZeroDivisors A) v
  refine ⟨minpoly A θ, C b2 * u', C b1 * v', b1 * b2, mul_ne_zero (nonZeroDivisors.ne_zero hb1)
    (nonZeroDivisors.ne_zero hb2), minpoly.monic hcint, minpoly.aeval A θ, hmin, ?_⟩
  apply Polynomial.map_injective (algebraMap A L) (IsFractionRing.injective A L)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.derivative_map,
    hu, hv, ← Polynomial.derivative_map, hmin]
  simp only [Polynomial.smul_eq_C_mul, Submonoid.smul_def, Algebra.smul_def, map_mul, Polynomial.algebraMap_eq] at *
  linear_combination (C (algebraMap A L b1) * C (algebraMap A L b2)) * huv

theorem constantCoeff_eval_map_shiftHom {k E : Type*} [Field k] [Field E] [Algebra k E] (a b : k) (t : E)
    (r : k) (P : (MvPolynomial (Fin 2) k)[X]) :
    PowerSeries.constantCoeff (eval (PowerSeries.C (algebraMap k E r)) (P.map (shiftHom a b t))) =
      algebraMap k E (eval r (P.map (MvPolynomial.eval ![a, b]))) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, eval_add, map_add, hp, hq]
  | monomial n c => simp [constantCoeff_shiftHom]

/-- **Hensel step.** If `p g + q g' = d` in `A[T]`, `A = k[x,y]`, `g` monic of positive degree, `k`
algebraically closed and `d(a,b) ≠ 0`, then `g(a + X, b + tX; T)` has a root in `E⟦X⟧`. -/
theorem exists_root_shiftHom {k E : Type*} [Field k] [IsAlgClosed k] [Field E] [Algebra k E]
    (g p q : (MvPolynomial (Fin 2) k)[X]) (d : MvPolynomial (Fin 2) k) (hg : g.Monic)
    (hgdeg : 0 < g.natDegree) (hbez : p * g + q * derivative g = C d) (a b : k)
    (hd : MvPolynomial.eval ![a, b] d ≠ 0) (t : E) :
    ∃ α : PowerSeries E, (g.map (shiftHom a b t)).IsRoot α := by
  set ev : MvPolynomial (Fin 2) k →+* k := MvPolynomial.eval ![a, b]
  have hgb : (g.map ev).Monic := hg.map ev
  have hdeg : (g.map ev).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hgb.ne_zero, hg.natDegree_map ev]
    exact_mod_cast hgdeg.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  have hbev := congrArg (fun P => eval r (P.map ev)) hbez
  simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, Polynomial.derivative_map,
    Polynomial.map_C, eval_C] at hbev
  rw [← Polynomial.derivative_map] at hbev
  have hr' : eval r (g.map ev) = 0 := hr
  rw [hr', mul_zero, zero_add] at hbev
  have h1 : eval r (derivative (g.map ev)) ≠ 0 := by
    intro h; rw [h, mul_zero] at hbev; exact hd hbev.symm
  refine exists_root_powerSeries (g.map (shiftHom a b t)) (hg.map _) (algebraMap k E r) ?_ ?_
  · rw [constantCoeff_eval_map_shiftHom, hr', map_zero]
  · rw [Polynomial.derivative_map, constantCoeff_eval_map_shiftHom, ← Polynomial.derivative_map]
    exact fun h => h1 ((algebraMap k E).injective (by rw [h, map_zero]))

theorem aevalEquivField_algebraMap {k F : Type*} [Field k] [Field F] [Algebra k F] {x y : F}
    (hxy : AlgebraicIndependent k ![x, y]) (a : MvPolynomial (Fin 2) k) :
    ((hxy.aevalEquivField (algebraMap (MvPolynomial (Fin 2) k)
      (FractionRing (MvPolynomial (Fin 2) k)) a) : IntermediateField.adjoin k (Set.range ![x, y])) : F) =
      MvPolynomial.aeval ![x, y] a := by
  have hinj : Function.Injective (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) k →ₐ[k] F) := hxy
  unfold AlgebraicIndependent.aevalEquivField
  rw [AlgEquiv.trans_apply, IntermediateField.equivOfEq_apply]
  show (IsFractionRing.liftAlgHom (hg := hinj) ((algebraMap _ (FractionRing (MvPolynomial (Fin 2) k))) a) : F) = _
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

theorem ratFunc_ringHom_ext {k Z : Type*} [Field k] [Semiring Z] (f g : RatFunc k →+* Z)
    (hk : ∀ c : k, f (algebraMap k (RatFunc k) c) = g (algebraMap k (RatFunc k) c))
    (hX : f RatFunc.X = g RatFunc.X) : f = g := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
  apply Polynomial.ringHom_ext
  · intro c
    simpa [RatFunc.algebraMap_C] using hk c
  · simpa [RatFunc.algebraMap_X] using hX

/-- Lifting `k(T)` into a field `L` containing an element `τ` that maps to `T` on both sides. -/
theorem exists_lift_ratFunc {k L F Z : Type*} [Field k] [Field L] [Field F] [Field Z]
    (iL : k →+* L) (jL : L →+* F) (iE : RatFunc k →+* F) (ψ : L →+* Z) (jE : RatFunc k →+* Z)
    (τ : L) (hF : ∀ c, jL (iL c) = iE (algebraMap k (RatFunc k) c))
    (hZ : ∀ c, ψ (iL c) = jE (algebraMap k (RatFunc k) c))
    (h1 : jL τ = iE RatFunc.X) (h2 : ψ τ = jE RatFunc.X) :
    ∀ e : RatFunc k, ∃ κ : L, jL κ = iE e ∧ ψ κ = jE e := by
  set φ : k[X] →+* L := Polynomial.eval₂RingHom iL τ with hφ
  have hnz : nonZeroDivisors k[X] ≤ Submonoid.comap φ (nonZeroDivisors L) := by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
    have : iE (algebraMap k[X] (RatFunc k) p) = 0 := by
      have e1 : iE (algebraMap k[X] (RatFunc k) p) = jL (φ p) := by
        have hp' : algebraMap k[X] (RatFunc k) = Polynomial.eval₂RingHom (algebraMap k (RatFunc k)) RatFunc.X := by
          apply Polynomial.ringHom_ext
          · intro c; simp [RatFunc.algebraMap_C]
          · simp [RatFunc.algebraMap_X]
        rw [hp', hφ]
        simp only [Polynomial.coe_eval₂RingHom]
        rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂]
        congr 1
        · ext c; simp [hF]
        · exact h1.symm
      rw [e1, h0, map_zero]
    exact hp0 ((RatFunc.algebraMap_injective k) ((map_eq_zero_iff _ iE.injective).mp this |>.trans (map_zero _).symm))
  set ε := RatFunc.liftRingHom φ hnz with hε
  have hεC : ∀ c : k, ε (algebraMap k (RatFunc k) c) = iL c := by
    intro c
    have e : algebraMap k (RatFunc k) c = algebraMap k[X] (RatFunc k) (Polynomial.C c) := by
      rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c]; rfl
    rw [e, hε, RatFunc.liftRingHom_algebraMap]
    simp [hφ]
  have hεX : ε RatFunc.X = τ := by
    rw [← RatFunc.algebraMap_X, hε, RatFunc.liftRingHom_algebraMap]
    simp [hφ]
  have hε1 : jL.comp ε = iE := by
    apply ratFunc_ringHom_ext
    · intro c; simp only [RingHom.comp_apply]; rw [hεC, hF]
    · simp only [RingHom.comp_apply]; rw [hεX, h1]
  have hε2 : ψ.comp ε = jE := by
    apply ratFunc_ringHom_ext
    · intro c; simp only [RingHom.comp_apply]; rw [hεC, hZ]
    · simp only [RingHom.comp_apply]; rw [hεX, h2]
  intro e
  exact ⟨ε e, by simpa using congrArg (fun f => f e) hε1, by simpa using congrArg (fun f => f e) hε2⟩

end KLOS.Bertini.Jouanolou

end
