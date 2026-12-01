module

public import LeanEval.Ore.Lie.TwistedE6.G.FourSrc
public import LeanEval.Ore.Lie.TwistedE6.G.FourFpfFinal
public import LeanEval.Ore.Lie.TwistedE6.G.FourCert7

/-!
# ²E₆(4) node 0: `four0_fpf` for the concrete source `fSrc`

The fixed-point-free half of `four0_cover_fpf`, from `four0_fpf_of_cert` and the eigenvalue
certificates for `fSrc` (`su6_cert_fSrc`, a647cea7).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Universal CFSG.LieType.Steinberg.Minuscule CFSG.LeanEval.Ore Matrix
  CFSG.LieType.CurtisTits CFSG.LeanEval.Ore.TwistedE6G
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- **Fixed-point-freeness of `z^m fSrc` on `NegRadN 0 1` and of `z^m fSrc⁻¹` on `RadN 0 1`,
`3 ∤ m`** (drop-in for the stub `four0_fpf` of `FourWire.lean`). -/
theorem four0_fpf_proof (hθ : ∀ c, θ (θ c) = c) (hk : Nat.card k = 4 ^ 2) (hFr : ∀ c, θ c = c ^ 4)
    (ν : kˣ) (hν : Units.map (θ : k →* k) ν = ν) (hν1 : ν ≠ 1) (hν2 : ν ^ 2 ≠ 1) (hν3 : ν ^ 3 = 1)
    (z : fixedGroup k θ) (hz : (z : e6Data_valid.minGroup k) = HL (levList0 ν))
    (hzL : z ∈ LeviN k θ (nf 0) hθ) (hcent : ∀ b ∈ LeviN k θ (nf 0) hθ, z * b = b * z) :
    (∀ m : ℤ, ¬ (3 : ℤ) ∣ m → ∀ y ∈ NegRadN k θ (nf 0) 1,
        (z ^ m * su6Hom θ (fSrc (by simpa using hk) hFr)) * y =
          y * (z ^ m * su6Hom θ (fSrc (by simpa using hk) hFr)) → y = 1) ∧
    (∀ m : ℤ, ¬ (3 : ℤ) ∣ m → ∀ y ∈ RadN k θ (nf 0) 1,
        (z ^ m * (su6Hom θ (fSrc (by simpa using hk) hFr))⁻¹) * y =
          y * (z ^ m * (su6Hom θ (fSrc (by simpa using hk) hFr))⁻¹) → y = 1) := by
  have hk16 : Nat.card k = 16 := by simpa using hk
  have h2 : (2 : k) = 0 := two_eq_zero_of_e16 hk16
  obtain ⟨hcN, hcP⟩ := su6_cert_fSrc hk16 hFr
  exact four0_fpf_of_cert hθ hk16 hFr h2 ν hν hν1 hν2 hν3 z hz hzL _ hcN hcP

end CFSG.LeanEval.Ore.TwistedE6Core
