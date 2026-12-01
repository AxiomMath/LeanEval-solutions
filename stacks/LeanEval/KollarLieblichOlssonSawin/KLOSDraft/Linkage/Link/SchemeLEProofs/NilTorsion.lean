module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Algebra
public import Mathlib.RingTheory.HopkinsLevitzki

set_option maxSynthPendingDepth 3

/-!
# Unipotent units are torsion free in characteristic `0`.
-/

@[expose] public noncomputable section

namespace KLOS.Link.SLE

theorem nilUnits_pow_eq_one {k B : Type*} [Field k] [CharZero k] [CommRing B] [Algebra k B]
    [Module.Finite k B] (u : Bˣ) (hu : u ∈ nilUnits B) (j : ℕ) (hj : 0 < j) (h : u ^ j = 1) :
    u = 1 := by
  haveI : IsArtinianRing B := IsArtinianRing.of_finite k B
  letI : Algebra ℚ B := ((algebraMap k B).comp (algebraMap ℚ k)).toAlgebra
  obtain ⟨e⟩ := nilUnits_addEquiv B
  let w : Additive (nilUnits B) := Additive.ofMul ⟨u, hu⟩
  have h1 : j • w = 0 := by
    apply Additive.toMul.injective
    apply Subtype.ext
    simpa [w] using h
  have h2 : j • e w = 0 := by rw [← map_nsmul, h1, map_zero]
  have h3 : e w = 0 := by
    have h4 : ((e w : nilradical B) : B) = 0 := by
      have := congrArg (fun z : nilradical B => (z : B)) h2
      simp only [AddSubmonoidClass.coe_nsmul, ZeroMemClass.coe_zero] at this
      have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne'
      calc ((e w : nilradical B) : B) = ((j : ℚ)⁻¹ * (j : ℚ)) • ((e w : nilradical B) : B) := by
            rw [inv_mul_cancel₀ hj', one_smul]
        _ = (j : ℚ)⁻¹ • (j • ((e w : nilradical B) : B)) := by
            rw [mul_smul, Nat.cast_smul_eq_nsmul]
        _ = 0 := by rw [this, smul_zero]
    exact Subtype.ext h4
  have h5 : w = 0 := e.injective (h3.trans (map_zero e).symm)
  have := congrArg (fun z : Additive (nilUnits B) => ((Additive.toMul z : nilUnits B) : Bˣ)) h5
  simpa [w] using this

end KLOS.Link.SLE

end
