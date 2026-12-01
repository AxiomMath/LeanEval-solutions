module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import StacksFrontier.AlgebraicGeometry.CurveLocalRing.Basic

set_option maxSynthPendingDepth 3

/-!
# Layer A: a divisibility valuation on regular local rings of dimension one

A regular local ring of Krull dimension one is a discrete valuation ring; this packages the
valuation as a function `ν : R → ℕ` such that `ν a ≤ ν b` implies `a ∣ b` for nonzero `a, b`.
It is used to compare two sections at a codimension-one point (`Orbits`, `FiniteOrbits`).

## Main results
* `KLOS.Lsim.exists_nat_val` : existence of `ν : R → ℕ` with `ν a ≤ ν b → a ∣ b` on nonzero elements.
-/

@[expose] public noncomputable section

namespace KLOS.Lsim

/-- A regular local ring of dimension one has a "valuation" `ν : R → ℕ` with
`a ≠ 0 → b ≠ 0 → ν a ≤ ν b → a ∣ b`. -/
theorem exists_nat_val (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
    (hd : ringKrullDim R = 1) (hreg : IsRegularLocalRing R) :
    ∃ ν : R → ℕ, ∀ a b : R, a ≠ 0 → b ≠ 0 → ν a ≤ ν b → a ∣ b := by
  have hD : IsDiscreteValuationRing R :=
    ((isDiscreteValuationRing_tfae_of_ringKrullDim_eq_one R hd).out 1 3).1 hreg
  refine ⟨fun x => (IsDiscreteValuationRing.addVal R x).toNat, fun a b ha hb hab => ?_⟩
  have hab' : (IsDiscreteValuationRing.addVal R a).toNat ≤ (IsDiscreteValuationRing.addVal R b).toNat := hab
  rw [← IsDiscreteValuationRing.addVal_le_iff_dvd]
  have h1 : IsDiscreteValuationRing.addVal R a ≠ ⊤ := by
    simpa [IsDiscreteValuationRing.addVal_eq_top_iff] using ha
  have h2 : IsDiscreteValuationRing.addVal R b ≠ ⊤ := by
    simpa [IsDiscreteValuationRing.addVal_eq_top_iff] using hb
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h1
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h2
  simp only [← hm, ← hn, ENat.toNat_coe] at hab' ⊢
  exact_mod_cast hab'

end KLOS.Lsim

end
