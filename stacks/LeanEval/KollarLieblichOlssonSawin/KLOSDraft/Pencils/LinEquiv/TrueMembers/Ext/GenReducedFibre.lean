module

public import StacksFrontier.RingTheory.GeometricallyIntegral.OpenLocus
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.TensorProduct.Basic

set_option maxSynthPendingDepth 3

/-!
# Nilpotents modulo `pT` in a geometrically reduced fibre

If `p` is a prime of `D` in the geometrically reduced fibre locus of `D → T`, and `x ∈ T` has a
power in `pT`, then `s x ∈ pT` for some `s ∈ D ∖ p`. (The fibre ring `κ ⊗_D T` is reduced, and the
kernel of `T → κ ⊗_D T` is the set of `x` with `s x ∈ pT` for some `s ∉ p`.)
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u

namespace KLOS.GenRed

/-- The field `Frac (D / p)` as a `D`-algebra. -/
def Fib (D : Type u) [CommRing D] (p : Ideal D) [p.IsPrime] : Type u := FractionRing (D ⧸ p)

instance instFieldFib (D : Type u) [CommRing D] (p : Ideal D) [p.IsPrime] : Field (Fib D p) :=
  inferInstanceAs (Field (FractionRing (D ⧸ p)))

instance instAlgebraPFib (D : Type u) [CommRing D] (p : Ideal D) [p.IsPrime] :
    Algebra (D ⧸ p) (Fib D p) :=
  inferInstanceAs (Algebra (D ⧸ p) (FractionRing (D ⧸ p)))

instance instIsFractionRingFib (D : Type u) [CommRing D] (p : Ideal D) [p.IsPrime] :
    IsFractionRing (D ⧸ p) (Fib D p) :=
  inferInstanceAs (IsFractionRing (D ⧸ p) (FractionRing (D ⧸ p)))

instance instAlgebraFib (D : Type u) [CommRing D] (p : Ideal D) [p.IsPrime] :
    Algebra D (Fib D p) :=
  ((algebraMap (D ⧸ p) (Fib D p)).comp (Ideal.Quotient.mk p)).toAlgebra

theorem ker_fib (D : Type u) [CommRing D] (p : Ideal D) [p.IsPrime] :
    RingHom.ker (algebraMap D (Fib D p)) = p := by
  ext d
  simp only [RingHom.mem_ker]
  show algebraMap (D ⧸ p) (Fib D p) (Ideal.Quotient.mk p d) = 0 ↔ d ∈ p
  rw [map_eq_zero_iff _ (IsFractionRing.injective (D ⧸ p) (Fib D p)),
    Ideal.Quotient.eq_zero_iff_mem]

/-- Core: a nilpotent-mod-`pT` element maps to zero in any `Z` receiving `T` and `κ`. -/
theorem map_eq_zero_of_pow_mem {D T Z κ : Type u} [CommRing D] [CommRing T] [Algebra D T]
    [CommRing Z] [Algebra D Z] [Field κ] [Algebra D κ] (p : Ideal D)
    (hker : RingHom.ker (algebraMap D κ) = p)
    (hred : IsReduced (T ⊗[D] κ))
    (f1 : T →ₐ[D] Z) (f2 : κ →ₐ[D] Z) (x : T) (n : ℕ)
    (hx : x ^ n ∈ p.map (algebraMap D T)) : f1 x = 0 := by
  have hJ : p.map (algebraMap D T) ≤ RingHom.ker
      (Algebra.TensorProduct.includeLeftRingHom : T →+* T ⊗[D] κ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    simp only [Ideal.mem_comap, RingHom.mem_ker]
    show (algebraMap D T a) ⊗ₜ[D] (1 : κ) = 0
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
    have : algebraMap D κ a = 0 := by
      have : a ∈ RingHom.ker (algebraMap D κ) := hker ▸ ha
      exact this
    rw [this]; simp
  have hnil : (Algebra.TensorProduct.includeLeftRingHom x : T ⊗[D] κ) ^ n = 0 := by
    rw [← map_pow]
    exact hJ hx
  have hx0 : (Algebra.TensorProduct.includeLeftRingHom x : T ⊗[D] κ) = 0 :=
    IsReduced.eq_zero _ ⟨n, hnil⟩
  have := congrArg (Algebra.TensorProduct.lift f1 f2 (fun _ _ => Commute.all _ _)) hx0
  simpa using this

/-- **Reducedness of the fibre.** -/
theorem exists_mul_mem_of_pow_mem {D T : Type u} [CommRing D] [CommRing T] [Algebra D T]
    (p : Ideal D) [hp : p.IsPrime]
    (hred : (⟨p, hp⟩ : PrimeSpectrum D) ∈ Algebra.geometricallyReducedFibreLocus D T)
    (x : T) (n : ℕ) (hx : x ^ n ∈ p.map (algebraMap D T)) :
    ∃ s : D, s ∉ p ∧ algebraMap D T s * x ∈ p.map (algebraMap D T) := by
  classical
  have hred' : IsReduced (T ⊗[D] Fib D p) := hred (Fib D p) (ker_fib D p)
  let S : Submonoid T := Algebra.algebraMapSubmonoid T p.primeCompl
  let I : Ideal (Localization S) := p.map (algebraMap D (Localization S))
  have h0 : ∀ d ∈ p, algebraMap D (Localization S ⧸ I) d = 0 := fun d hd =>
    (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.mem_map_of_mem _ hd)
  have hunit : ∀ d : D, d ∉ p → IsUnit (algebraMap D (Localization S ⧸ I) d) := by
    intro d hd
    have : IsUnit (algebraMap D (Localization S) d) := by
      rw [IsScalarTower.algebraMap_apply D T (Localization S)]
      exact IsLocalization.map_units (Localization S) (⟨algebraMap D T d, d, hd, rfl⟩ : S)
    exact this.map (Ideal.Quotient.mk I)
  let g0 : D ⧸ p →+* Localization S ⧸ I := Ideal.Quotient.lift p (algebraMap D _) h0
  have hg0 : ∀ y : nonZeroDivisors (D ⧸ p), IsUnit (g0 y) := by
    intro y
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (y : D ⧸ p)
    have hne : (y : D ⧸ p) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    have hdp : d ∉ p := fun h => hne (by rw [← hd]; exact Ideal.Quotient.eq_zero_iff_mem.2 h)
    rw [← hd]
    exact hunit d hdp
  let g : Fib D p →+* Localization S ⧸ I := IsLocalization.lift hg0
  have hg : ∀ d : D, g (algebraMap D (Fib D p) d) = algebraMap D _ d := by
    intro d
    show g (algebraMap (D ⧸ p) (Fib D p) (Ideal.Quotient.mk p d)) = _
    rw [IsLocalization.lift_eq]
    rfl
  let f1 : T →ₐ[D] Localization S ⧸ I :=
    (Ideal.Quotient.mkₐ D I).comp (IsScalarTower.toAlgHom D T (Localization S))
  let f2 : Fib D p →ₐ[D] Localization S ⧸ I := { g with commutes' := hg }
  have hz : f1 x = 0 := map_eq_zero_of_pow_mem p (ker_fib D p) hred' f1 f2 x n hx
  have hmem : algebraMap T (Localization S) x ∈
      (p.map (algebraMap D T)).map (algebraMap T (Localization S)) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    exact (Ideal.Quotient.eq_zero_iff_mem).1 hz
  obtain ⟨⟨y, m⟩, hym⟩ := (IsLocalization.mem_map_algebraMap_iff S (Localization S)).1 hmem
  have hym' : algebraMap T (Localization S) (x * (m : T)) = algebraMap T (Localization S) y := by
    simpa using hym
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists S (Localization S)).1 hym'
  obtain ⟨d, hd, hdc⟩ := (c * m).2
  refine ⟨d, hd, ?_⟩
  have : (c : T) * (m : T) * x = (c : T) * y := by
    have h2 : (c : T) * (x * (m : T)) = (c : T) * y := hc
    rw [← h2]; ring
  have h3 : algebraMap D T d * x = (c : T) * y := by
    rw [hdc]; simpa using this
  rw [h3]
  exact Ideal.mul_mem_left _ _ y.2

end KLOS.GenRed

end
