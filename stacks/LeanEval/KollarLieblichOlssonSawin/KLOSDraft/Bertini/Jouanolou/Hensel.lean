module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Algebraic closedness via an embedding into `Frac E⟦X⟧`

The elementary core of the Jouanolou argument (book 10.1.13): if a field extension `F/E` embeds
over `E` into the fraction field of the power series ring `E⟦X⟧`, then `E` is algebraically closed
in `F`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Bertini.Jouanolou

/-- An element of `E⟦X⟧` algebraic over `E` is a constant. -/
theorem powerSeries_eq_C_of_isAlgebraic {E : Type*} [Field E] (z : PowerSeries E)
    (hz : IsAlgebraic E z) : ∃ c : E, z = PowerSeries.C c := by
  refine ⟨PowerSeries.constantCoeff z, ?_⟩
  set c := PowerSeries.constantCoeff z
  by_contra hne
  set y : PowerSeries E := z - PowerSeries.C c with hy
  have hy0 : y ≠ 0 := sub_ne_zero.mpr hne
  have hyc : PowerSeries.constantCoeff y = 0 := by simp [hy, c]
  have hya : IsAlgebraic E y := by
    have : IsAlgebraic E (PowerSeries.C c) := isAlgebraic_algebraMap c
    exact hz.sub this
  have hint : IsIntegral E y := hya.isIntegral
  set m := minpoly E y with hm
  have hmy : aeval y m = 0 := minpoly.aeval E y
  have hm0 : m.coeff 0 ≠ 0 := by
    intro h0
    have hX : (X : E[X]) ∣ m := by
      rw [Polynomial.X_dvd_iff]; exact h0
    have hirr := minpoly.irreducible hint
    obtain ⟨q, hq⟩ := hX
    rcases hirr.isUnit_or_isUnit hq with h | h
    · exact Polynomial.not_isUnit_X h
    · have hqu : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_degree_eq_zero (by
        exact Polynomial.degree_eq_zero_of_isUnit h)
      have : aeval y m = y * aeval y q := by rw [hq]; simp
      rw [hmy] at this
      rcases mul_eq_zero.mp this.symm with h1 | h1
      · exact hy0 h1
      · have hu : IsUnit (q.coeff 0) := by
          rw [hqu] at h; exact Polynomial.isUnit_C.mp h
        rw [hqu] at h1
        simp at h1
        exact hu.ne_zero h1
  have key : aeval y m = y * aeval y (Polynomial.divX m) + PowerSeries.C (m.coeff 0) := by
    have e := congrArg (aeval y : E[X] →ₐ[E] PowerSeries E) (Polynomial.divX_mul_X_add m)
    rw [map_add, map_mul, aeval_X, aeval_C] at e
    rw [← e, mul_comm]
    rfl
  rw [hmy] at key
  have h2 := congrArg PowerSeries.constantCoeff key
  simp [hyc] at h2
  exact hm0 h2.symm

/-- **Core of 10.1.13.** If a field extension `F/E` embeds over `E` into the fraction field of
`E⟦X⟧`, then `E` is algebraically closed in `F`. -/
theorem algebraicClosure_eq_bot_of_embedding {E F : Type*} [Field E] [Field F] [Algebra E F]
    (j : F →ₐ[E] FractionRing (PowerSeries E)) : algebraicClosure E F = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hxa : IsAlgebraic E x := mem_algebraicClosure_iff.mp hx
  have hja : IsAlgebraic E (j x) := IsAlgebraic.algHom j hxa
  have hjint : IsIntegral (PowerSeries E) (j x) := hja.isIntegral.tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hjint
  have hza : IsAlgebraic E z := by
    have : IsAlgebraic E (algebraMap (PowerSeries E) (FractionRing (PowerSeries E)) z) := by
      rw [hz]; exact hja
    exact (isAlgebraic_algebraMap_iff (IsFractionRing.injective (PowerSeries E)
      (FractionRing (PowerSeries E)))).mp this
  obtain ⟨c, hc⟩ := powerSeries_eq_C_of_isAlgebraic z hza
  have : j x = j (algebraMap E F c) := by
    rw [AlgHom.commutes, ← hz, hc]
    rfl
  have hx' : x = algebraMap E F c := j.toRingHom.injective (by simpa using this)
  exact IntermediateField.mem_bot.mpr ⟨c, hx'.symm⟩

/-- **Hensel's lemma in `E⟦X⟧`.** A monic polynomial over `E⟦X⟧` whose reduction mod `X` has a
simple root `r ∈ E` has a root in `E⟦X⟧`. -/
theorem exists_root_powerSeries {E : Type*} [Field E] (P : Polynomial (PowerSeries E))
    (hP : P.Monic) (r : E)
    (h0 : PowerSeries.constantCoeff (Polynomial.eval (PowerSeries.C r) P) = 0)
    (h1 : PowerSeries.constantCoeff (Polynomial.eval (PowerSeries.C r) (Polynomial.derivative P)) ≠ 0) :
    ∃ a : PowerSeries E, P.IsRoot a := by
  haveI : HenselianRing (PowerSeries E) (Ideal.span {(PowerSeries.X : PowerSeries E)}) :=
    inferInstance
  have hmem : Polynomial.eval (PowerSeries.C r) P ∈ Ideal.span {(PowerSeries.X : PowerSeries E)} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]; exact h0
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries E)})
      (Polynomial.eval (PowerSeries.C r) (Polynomial.derivative P))) := by
    refine IsUnit.map _ ?_
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.mpr h1
  obtain ⟨a, ha, -⟩ := HenselianRing.is_henselian (I := Ideal.span {(PowerSeries.X : PowerSeries E)})
    P hP (PowerSeries.C r) hmem hunit
  exact ⟨a, ha⟩

/-- **Embedding form of the Hensel step.** `F ⊇ K0` with `F = K0(θ)` (`θ` integral), a ring hom
`ψ : K0 → Frac E⟦X⟧` such that the minimal polynomial of `θ` has a root in `Frac E⟦X⟧` after
applying `ψ`, and such that `ψ` is compatible with the `E`-structures; then `E` is
algebraically closed in `F`. -/
theorem algebraicClosure_eq_bot_of_root {E F K0 : Type*} [Field E] [Field F] [Field K0]
    [Algebra E F] [Algebra K0 F] (ψ : K0 →+* FractionRing (PowerSeries E)) (θ : F)
    (hθ : IntermediateField.adjoin K0 {θ} = ⊤) (hint : IsIntegral K0 θ)
    (ρ : FractionRing (PowerSeries E))
    (hρ : Polynomial.eval₂ ψ ρ (minpoly K0 θ) = 0)
    (hcompat : ∀ e : E, ∃ κ : K0, algebraMap K0 F κ = algebraMap E F e ∧
      ψ κ = algebraMap E (FractionRing (PowerSeries E)) e) :
    algebraicClosure E F = ⊥ := by
  letI : Algebra K0 (FractionRing (PowerSeries E)) := ψ.toAlgebra
  have hmem : ρ ∈ (minpoly K0 θ).aroots (FractionRing (PowerSeries E)) := by
    rw [Polynomial.mem_aroots]
    exact ⟨minpoly.ne_zero hint, by rw [Polynomial.aeval_def]; exact hρ⟩
  let φ : IntermediateField.adjoin K0 {θ} →ₐ[K0] FractionRing (PowerSeries E) :=
    (IntermediateField.algHomAdjoinIntegralEquiv K0 hint).symm ⟨ρ, hmem⟩
  let j' : F →ₐ[K0] FractionRing (PowerSeries E) :=
    φ.comp ((IntermediateField.equivOfEq hθ).symm.toAlgHom.comp
      (IntermediateField.topEquiv (F := K0) (E := F)).symm.toAlgHom)
  let j : F →ₐ[E] FractionRing (PowerSeries E) :=
    { j'.toRingHom with
      commutes' := fun e => by
        obtain ⟨κ, hκ, hψκ⟩ := hcompat e
        show j' (algebraMap E F e) = _
        rw [← hκ, AlgHom.commutes]
        exact hψκ }
  exact algebraicClosure_eq_bot_of_embedding j

end KLOS.Bertini.Jouanolou

end
