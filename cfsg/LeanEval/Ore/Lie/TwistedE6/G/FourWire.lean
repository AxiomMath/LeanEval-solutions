module

public import LeanEval.Ore.Lie.TwistedE6.G.FourSrc
public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelCover16
public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelF16
public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelGoodFlipSing
public import LeanEval.Ore.Lie.TwistedE6.G.SU6Rg
public import LeanEval.Ore.Lie.TwistedE6.G.FourFpfThm
public import LeanEval.Ore.Lie.TwistedE6.G.Z0Datum

/-!
# ²E₆(4), node 0: wiring `four0_cover_fpf` from its named inputs

`four0_cover_fpf_of`: the SU₆ cover is `su6_cover_of_detbit` transported along
`su6EquivSUn`; the fixed-point-freeness statements for `fSrc` are taken as hypotheses.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Universal CFSG.LieType.Steinberg.Minuscule CFSG.LeanEval.Ore Matrix
  CFSG.LieType.CurtisTits CFSG.LeanEval.Ore.TwistedE6G CFSG.LeanEval.Ore.SUn
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem theta_invol16 (hk : Nat.card k = 16) (hFr : ∀ c, θ c = c ^ 4) : ∀ c, θ (θ c) = c := by
  intro c
  classical
  haveI : Fintype k := Fintype.ofFinite k
  rw [hFr, hFr, ← pow_mul]
  have h16 : Fintype.card k = 16 := by rw [← Nat.card_eq_fintype_card]; exact hk
  have := FiniteField.pow_card c
  rw [h16] at this
  simpa using this

theorem hcovU_of_goodFlip (hk : Nat.card k = 16) (hFr : ∀ c, θ c = c ^ 4) :
    ∀ A ∈ SUn θ 6, ∃ P ∈ SUn θ 6, ∃ Q ∈ SUn θ 6,
      A = P * levG θ (B16GL (e16 hk)) * P⁻¹ * (Q * (levG θ (B16GL (e16 hk)))⁻¹ * Q⁻¹) := by
  haveI : CharP k 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (two_eq_zero_of_e16 hk)
  have hB : B16GL (e16 hk) = B16G (e16 hk) := Units.ext rfl
  have hθf : θ = SUn.F16.frob4 k := RingHom.ext fun x => by rw [hFr, SUn.F16.frob4_apply]
  subst hθf
  have hGF : GoodFlip (SUn.F16.frob4 k) :=
    CFSG.LeanEval.Ore.SUn.goodFlip_all (SUn.F16.frob4_frob4 hk) (SUn.F16.frob4_norm_surj hk)
      (let ⟨ω, h1, h2, h3⟩ := SUn.F16.exists_cube_root hk; ⟨ω, h3, h1, h2⟩)
  rw [hB]
  exact su6_cover_of_detbit (e16 hk) hFr (theta_invol16 hk hFr) hGF

/-- the `SUn` cover of `f'` transports to the `SU6` cover of `fSrc` -/
theorem fSrc_cover (hk : Nat.card k = 16) (hFr : ∀ c, θ c = c ^ 4)
    (hcovU : ∀ A ∈ SUn θ 6, ∃ P ∈ SUn θ 6, ∃ Q ∈ SUn θ 6,
      A = P * levG θ (B16GL (e16 hk)) * P⁻¹ * (Q * (levG θ (B16GL (e16 hk)))⁻¹ * Q⁻¹)) :
    ∀ A : SU6 θ, ∃ P Q : SU6 θ, A = P * fSrc hk hFr * P⁻¹ * (Q * (fSrc hk hFr)⁻¹ * Q⁻¹) := by
  intro A
  set e := su6EquivSUn (θ := θ) (two_eq_zero_of_e16 hk)
  obtain ⟨P, hP, Q, hQ, h⟩ := hcovU _ (e A).2
  refine ⟨e.symm ⟨P, hP⟩, e.symm ⟨Q, hQ⟩, e.injective ?_⟩
  apply Subtype.ext
  have hf := su6Equiv_fSrc hk hFr
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, Subgroup.coe_mul, Subgroup.coe_inv]
  rw [hf]
  exact h

/-- **Node-0 SU₆(4) source with cover and fixed-point-freeness**, from the two stubs
`four0_fpf_proof`, `su6_cover_of_detbit` and `goodFlip_all`. -/
theorem four0_cover_fpf (hθ : ∀ c, θ (θ c) = c) (hk : Nat.card k = 4 ^ 2) (hFr : ∀ c, θ c = c ^ 4)
    (ν : kˣ) (hν : Units.map (θ : k →* k) ν = ν) (hν1 : ν ≠ 1) (hν2 : ν ^ 2 ≠ 1) (hν3 : ν ^ 3 = 1)
    (z : fixedGroup k θ) (hz : (z : e6Data_valid.minGroup k) = HL (levList0 ν))
    (hzL : z ∈ LeviN k θ (nf 0) hθ) (hcent : ∀ b ∈ LeviN k θ (nf 0) hθ, z * b = b * z) :
    ∃ f : SU6 θ, (∀ A : SU6 θ, ∃ P Q : SU6 θ, A = P * f * P⁻¹ * (Q * f⁻¹ * Q⁻¹)) ∧
      (∀ m : ℤ, ¬ (3 : ℤ) ∣ m → ∀ y ∈ NegRadN k θ (nf 0) 1,
        (z ^ m * su6Hom θ f) * y = y * (z ^ m * su6Hom θ f) → y = 1) ∧
      (∀ m : ℤ, ¬ (3 : ℤ) ∣ m → ∀ y ∈ RadN k θ (nf 0) 1,
        (z ^ m * (su6Hom θ f)⁻¹) * y = y * (z ^ m * (su6Hom θ f)⁻¹) → y = 1) := by
  obtain ⟨hneg, hpos⟩ := four0_fpf_proof hθ hk hFr ν hν hν1 hν2 hν3 z hz hzL hcent
  exact ⟨fSrc (by simpa using hk) hFr,
    fSrc_cover (by simpa using hk) hFr
      (hcovU_of_goodFlip (by simpa using hk) hFr), hneg, hpos⟩

end CFSG.LeanEval.Ore.TwistedE6Core
