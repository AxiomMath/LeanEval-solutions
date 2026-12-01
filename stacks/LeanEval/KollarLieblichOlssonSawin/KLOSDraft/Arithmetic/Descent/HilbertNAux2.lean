module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertNAux1

set_option maxSynthPendingDepth 3

/-!
# Auxiliary: splitting off the first variable
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Descent

variable (k : Type*) [Field k] (n : ℕ)

/-- `A_n = k[T₁,…,T_n]`. -/
abbrev PolyN := MvPolynomial (Fin n) k

/-- `k(T₁..T_n)`. -/
abbrev FracN := FractionRing (PolyN k n)

/-- A polynomial over `k[T₀,…,T_n]` seen as an element of `(k(T₁..T_n)[T₀])[X]`. -/
def toFrac2 (f : (MvPolynomial (Fin (n + 1)) k)[X]) : (Polynomial (FracN k n))[X] :=
  (f.map (MvPolynomial.finSuccEquiv k n : MvPolynomial (Fin (n + 1)) k →+* (PolyN k n)[X])).map
    (mapRingHom (algebraMap (PolyN k n) (FracN k n)))

/-- A polynomial over `k[T₀,…,T_n]` seen as an element of `(k[T₁..T_n][T₀])[X]`. -/
def toPoly2 (f : (MvPolynomial (Fin (n + 1)) k)[X]) : (Polynomial (PolyN k n))[X] :=
  f.map (MvPolynomial.finSuccEquiv k n : MvPolynomial (Fin (n + 1)) k →+* (PolyN k n)[X])

theorem exists_phi :
    ∃ Φ : FractionRing (MvPolynomial (Fin (n + 1)) k) ≃+* RatFunc (FracN k n),
      ∀ a, Φ (algebraMap _ _ a) =
        polyToRatFunc (PolyN k n) (MvPolynomial.finSuccEquiv k n a) := by
  refine ⟨(IsFractionRing.ringEquivOfRingEquiv
      (MvPolynomial.finSuccEquiv k n).toRingEquiv).trans
      (fractionRingPolynomialEquiv (PolyN k n)), fun a => ?_⟩
  simp only [RingEquiv.trans_apply]
  erw [IsLocalization.ringEquivOfRingEquiv_eq]
  letI := (polyToRatFunc (PolyN k n)).toAlgebra
  haveI := polyToRatFunc_isFractionRing (PolyN k n)
  exact (FractionRing.algEquiv (PolyN k n)[X] (RatFunc (FracN k n))).commutes _

theorem irreducible_toFrac2 {f : (MvPolynomial (Fin (n + 1)) k)[X]}
    (hf : Irreducible (f.map (algebraMap (MvPolynomial (Fin (n + 1)) k)
      (FractionRing (MvPolynomial (Fin (n + 1)) k))))) :
    Irreducible ((toFrac2 k n f).map (algebraMap (Polynomial (FracN k n))
      (RatFunc (FracN k n)))) := by
  obtain ⟨Φ, hΦ⟩ := exists_phi k n
  have h1 : Irreducible (Polynomial.mapEquiv Φ
      (f.map (algebraMap (MvPolynomial (Fin (n + 1)) k)
        (FractionRing (MvPolynomial (Fin (n + 1)) k))))) :=
    hf.map (Polynomial.mapEquiv Φ)
  rw [Polynomial.mapEquiv_apply] at h1
  have hcomp : (Φ : _ →+* _).comp (algebraMap (MvPolynomial (Fin (n + 1)) k)
        (FractionRing (MvPolynomial (Fin (n + 1)) k))) =
      (algebraMap (Polynomial (FracN k n)) (RatFunc (FracN k n))).comp
        ((mapRingHom (algebraMap (PolyN k n) (FracN k n))).comp
          (MvPolynomial.finSuccEquiv k n : MvPolynomial (Fin (n + 1)) k →+* (PolyN k n)[X])) :=
    RingHom.ext hΦ
  have : (toFrac2 k n f).map (algebraMap (Polynomial (FracN k n)) (RatFunc (FracN k n))) =
      f.map ((Φ : _ →+* _).comp (algebraMap (MvPolynomial (Fin (n + 1)) k)
        (FractionRing (MvPolynomial (Fin (n + 1)) k)))) := by
    rw [hcomp, toFrac2, Polynomial.map_map, Polynomial.map_map]
    rfl
  rw [this, ← Polynomial.map_map]
  exact h1

end KLOS.Descent

end
