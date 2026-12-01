module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Eigenspace
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Two.Twist
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspCommonGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspCommonCoefficient

set_option maxSynthPendingDepth 3

/-!
# POS-ORTH: orthogonality of the twist to the kernel of `ℓ` on `V`

Math (BLUEPRINT-POS.md, step 3; BLUEPRINT-POS-2.md for the prime 2): for `v ∈ V` joint eigen, `ρ_v(n) = ρ_v(1) a(n)` for
`(n, 2q) = 1` (`OriginalHeckeCoefficients.recurrence_not_dvd`, level `q²`, trivial character, the SAME `μ_p`), so
`ℓ v = 0 ⟹ ρ_v(n) = 0` for all `(n, 2q) = 1` (ORTH-a).  Then the twist `dualTwist χ F_v` of `v` by `χ̄` has vanishing
odd coefficients, hence vanishes (`POS.Two.dualTwist_eq_zero`: Fourier uniqueness if `2 ∣ q`, Atkin–Lehner-type
vanishing `POS.Two.eq_zero_of_halfPeriod` if `2 ∤ q`), and twist adjointness gives `v ⟂ twistL2 χ u` (ORTH-b).
References: Katok–Sarnak 1993 §3; Atkin–Lehner 1970.-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex CompactQuotientL2 MeasureTheory EffectiveNebentypus AutomorphicLaplacian CongruenceSubgroup
open scoped InnerProductSpace

variable {q : ℕ} [NeZero q]

/-- **ORTH-a** (Hecke multiplicativity).  A joint eigenvector `v ∈ V` with `ℓ_y v = 0` (and `W(y) ≠ 0`) has all
Fourier coefficients `ρ_v(n)` vanishing for `(n, 2q) = 1`: `ρ_v(n) = ρ_v(1) a(n)`
(`OriginalHeckeCoefficients.recurrence_not_dvd`, `POS.coefficient_int_eq_zero_of_coefficient_one_eq_zero`,
level `q²`, trivial character, `T_p` for primes `p ∤ 2q`), and `ell_spec` gives `ρ_v(1) W(y) = ℓ_y v = 0`.
Stated for a continuous function `F` a.e. equal to the representative (the pointwise `representative` is only an\na.e.-class choice, so its coefficients are not meaningful), at every height `y'`. -/
theorem coeff_eq_zero_of_ell_eq_zero {χ : DirichletCharacter ℂ q}
    (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) {y : ℝ} (hy : 0 < y)
    (hW : OriginalPoincareBessel.profile (Complex.sqrt (1/4 - (B.lam k : ℂ))) 1 y ≠ 0)
    (v : DomainL2 (q*q))
    (hv : v ∈ jointEigenspace (q := q) (B.lam k) (twistPar B k) (fun p => B.μ p k))
    {F : ℍ → ℂ} (hF : Continuous F)
    (hFv : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) v =ᵐ[volume] F)
    (h0 : ell y v = 0) (n : ℤ) (hn : n.natAbs.Coprime (2 * q)) {y' : ℝ} (hy' : 0 < y') :
    SmoothInfinityCoefficient.coefficient F n y' = 0 := by
  obtain ⟨hc, ⟨hd, hlap⟩, hR, hT⟩ := hv
  set u : Domain (character (1 : DirichletCharacter ℂ (q*q)))
    (norm_character (1 : DirichletCharacter ℂ (q*q))) := ⟨v, hd⟩ with hu
  have hn0 : n ≠ 0 := by
    rintro rfl
    have : (2 * q) = 1 := by simpa using hn
    have := NeZero.pos q
    omega
  -- first coefficient vanishes
  have h1 : OriginalHeckeCoefficients.coefficient (1 : DirichletCharacter ℂ (q*q)) u (B.lam k) hlap 1
      = 0 := by
    have e := SmoothInfinityCoefficient.equals_profile (1 : DirichletCharacter ℂ (q*q)) u (B.lam k)
      hlap F hF hFv 1 one_ne_zero hy
    rw [← ell_spec y hy _ _ _ v ⟨hc, ⟨hd, hlap⟩, hR, hT⟩ hF hFv, h0] at e
    exact (mul_eq_zero.mp e.symm).resolve_right hW
  -- positive indices coprime to 2q
  have hpos : ∀ m : ℕ, m.Coprime (2 * q) →
      OriginalHeckeCoefficients.coefficient (1 : DirichletCharacter ℂ (q*q)) u (B.lam k) hlap (m : ℤ)
        = 0 := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact OriginalHeckeCoefficients.coefficient_zero _ _ _ _
    have hmq : m.Coprime (q*q) := Nat.Coprime.mul_right (Nat.Coprime.coprime_mul_left_right hm)
      (Nat.Coprime.coprime_mul_left_right hm)
    have hh : OriginalTwistedHeckeRecurrence.coefficient (1 : DirichletCharacter ℂ (q*q)) u (B.lam k)
        hlap m = 0 := by
      apply HeckePrimeRecursion.zero_of_one (2 * q) (a := fun p => (B.μ p k : ℂ))
        (f := OriginalTwistedHeckeRecurrence.coefficient (1 : DirichletCharacter ℂ (q*q)) u (B.lam k) hlap)
        ?_ ?_ m hm0 hm
      · intro p hp hpq j hj _
        haveI : Fact p.Prime := ⟨hp⟩
        have hp2 : p ≠ 2 := by
          rintro rfl
          exact absurd (Nat.Coprime.coprime_mul_right_right hpq) (by decide)
        have hpqq : p.Coprime (q*q) := Nat.Coprime.mul_right (Nat.Coprime.coprime_mul_left_right hpq)
          (Nat.Coprime.coprime_mul_left_right hpq)
        exact OriginalTwistedHeckeRecurrence.recurrence (1 : DirichletCharacter ℂ (q*q)) u (B.lam k)
          hlap p hpqq (B.μ p k) (by
            rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p (q*q)).mpr hpqq), one_smul]
            exact hT p hp hpqq hp2) j hj
      · rw [OriginalTwistedHeckeRecurrence.coefficient_one]; exact h1
    change (1 : DirichletCharacter ℂ (q*q)) (m : ZMod (q*q)) * _ = 0 at hh
    exact (mul_eq_zero.mp hh).resolve_left (HeckeCharacterTwist.character_ne_zero _ hmq)
  have hρ : OriginalHeckeCoefficients.coefficient (1 : DirichletCharacter ℂ (q*q)) u (B.lam k) hlap n
      = 0 := by
    rcases Int.natAbs_eq n with h | h
    · rw [h]; exact hpos _ hn
    · rw [h, OriginalInfinityCoefficientParity.coefficient_parity _ u (B.lam k) hlap (twistPar B k) hR,
        hpos _ hn, mul_zero]
  rw [SmoothInfinityCoefficient.equals_profile (1 : DirichletCharacter ℂ (q*q)) u (B.lam k) hlap F hF hFv
    n hn0 hy', hρ, zero_mul]

/-- **ORTH-b** (all `q`).  If `v ∈ V` is a cusp form of level `q²` all of whose Fourier coefficients at indices `n`
with `(n, 2q) = 1` vanish, then `v ⟂ twistL2 χ u`.  Proof: regular representative `F` (`POS.Two.exists_regular_rep`),
`dualTwist χ F = 0` (`POS.Two.dualTwist_eq_zero`), twist adjointness (`POS.Two.inner_twistL2_eq_zero_of_dualTwist_eq_zero`). -/
theorem inner_twistL2_eq_zero_of_coeff_eq_zero {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
    (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) (lam' par : ℝ) (μ : ℕ → ℝ)
    (v : DomainL2 (q*q)) (hv : v ∈ jointEigenspace (q := q) lam' par μ)
    (hv0 : ∀ F : ℍ → ℂ, Continuous F →
      CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) v =ᵐ[volume] F →
      ∀ n : ℤ, n.natAbs.Coprime (2 * q) → ∀ y' : ℝ, 0 < y' →
      SmoothInfinityCoefficient.coefficient F n y' = 0) :
    ⟪twistL2 χ u lam he, v⟫_ℂ = 0 := by
  obtain ⟨F, hF, hFv⟩ := Two.exists_regular_rep lam' par μ v hv
  exact Two.inner_twistL2_eq_zero_of_dualTwist_eq_zero χ hχ u lam he hc v hF hFv
    (Two.dualTwist_eq_zero χ hχ hF (hv0 F hF.continuous hFv))

theorem orth {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) {y : ℝ} (hy : 0 < y)
    (hW : OriginalPoincareBessel.profile (Complex.sqrt (1/4 - (B.lam k : ℂ))) 1 y ≠ 0)
    (v : DomainL2 (q*q))
    (hv : v ∈ jointEigenspace (q := q) (B.lam k) (twistPar B k) (fun p => B.μ p k))
    (h0 : ell y v = 0) :
    ⟪twistVec B k, v⟫_ℂ = 0 :=
  inner_twistL2_eq_zero_of_coeff_eq_zero hχ (B.vector k) (B.lam k) (B.he k) (B.e k).property
    (B.lam k) (twistPar B k) (fun p => B.μ p k) v hv
    fun F hF hFv n hn _ hy' => coeff_eq_zero_of_ell_eq_zero B k hy hW v hv hF hFv h0 n hn hy'

end DirichletWeylBound.POS
