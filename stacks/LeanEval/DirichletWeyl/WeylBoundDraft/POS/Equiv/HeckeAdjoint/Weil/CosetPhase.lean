module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.PhasePowTwo
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Crt
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.WordIndep

set_option maxSynthPendingDepth 3

/-!
# Weil D2 for general `N` and the per-coset `S`-law

`coset_phase_general` (D2): write `N = 2^s * m` with `m` odd; a good chain for `2^s`
(`exists_goodChain_pow_two`) gives the multiplier statement for `2^s` (`weil_multiplier`), `WeilMultiplier.crt`
passes to `2^s * m`, `wm_of_wm_word` to the given word, and `coset_phase_of_wm` finishes.
Then `coset_S_law` (E).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane RapidPeterssonPairing
open scoped MatrixGroups
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
  TernaryThetaRectangularVectorPhase

namespace Weil

variable {N : ℕ} [NeZero N]

variable (p : ℕ) [Fact p.Prime] (h : p.Coprime (2 * N))

/-- **(D2)** Phase / modulus bookkeeping: any constant `lam` satisfying the intertwining identity of
`coset_intertwine` **for `ε = epsOf b`** satisfies
(*numerically verified*, `t3.py`: the ratio LHS/RHS is exactly `1` at several `τ`, `N = 1`, `p = 3, 5`, both
parities, every non-trivial coset, with `sFactor` as in Lean (`normalizedSFactor`, principal `cpow` in `factor`),
`Coset.coeff`, `twistWeight` with `G_p = Σ (k/p) e(k/p)`; for the *wrong* sign `ε = -epsOf b` the ratio is `-1` on
some cosets, so the parity matching `ε = epsOf b` is essential)
`w(Sτ) · coeff_c · J_w(M_{c'}τ) · conj(sFactor τ) · lam = w(τ) · coeff_{c'}`
(`w = weight b`).  Moduli: `weight_inverted_mul`, `‖J_w‖`, `‖lam‖`; phase: Gauss sum `G_p = √p` / `i√p`
vs `twistWeight`, Jacobi symbols from the Euclid word.  May need to be split by coset type. -/
theorem coset_phase_general (b : Bool) (c c' : Coset p) (hc1 : c ≠ .dil) (hc2 : c ≠ .shift 0)
    (hc3 : c ≠ .twist 0) (hc' : c' = Coset.act p N h ModularGroup.S c) (g' : SL(2, ℤ))
    (hg' : ∀ τ : ℍ, Coset.point p N c (ModularGroup.S • τ) = g' • Coset.point p N c' τ)
    (w : List Letter) (hw : wordMat w = g') (hpos : 0 < g' 1 0) (lam : ℂ)
    (hlam : lam = kapEps N w (epsOf b) * (Fintype.card (Residues (width N) (period N)) : ℂ))
    (τ : ℍ) :
    (weight b (TernaryThetaFourierInversion.inverted τ) : ℂ) * Coset.coeff p b c *
        wordJ N b w (Coset.point p N c' τ) * star (sFactor N b τ) * lam =
      (weight b τ : ℂ) * Coset.coeff p b c' := by
  obtain ⟨s, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := N) (NeZero.ne N)
  haveI : NeZero m := ⟨hm.pos.ne'⟩
  haveI : NeZero (2 ^ s) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hcop : (g' 1 0).natAbs.Coprime (2 * (2 ^ s * m)) := by
    rcases phase_data p h c c' hc1 hc2 hc3 g' hg' hpos with
      ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ <;> rw [h1]
    · simpa [Int.natAbs_pow] using h.pow_left 2
    · simpa using h
    · simpa using h
  have hm' : m.Coprime (2 * 2 ^ s) := by
    refine Nat.Coprime.mul_right (hm.coprime_two_right.symm.symm) ?_
    exact (Nat.Coprime.pow_right _ hm.coprime_two_right)
  have hcop' : (g' 1 0).natAbs.Coprime (2 * 2 ^ s) :=
    hcop.coprime_dvd_right (mul_dvd_mul_left 2 (dvd_mul_right _ _))
  obtain ⟨w₀, hw₀, hgc⟩ := exists_goodChain_pow_two (N := 2 ^ s)
    (fun q hq hqd => (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow hqd)) g' hcop'
  have h1 : WeilMultiplier (2 ^ s) w₀ := fun b σ => weil_multiplier b w₀ hgc σ
  have h2 : WeilMultiplier (2 ^ s * m) w₀ := WeilMultiplier.crt hm' (by rw [hw₀]; exact hcop) h1
  refine coset_phase_of_wm p h b c c' hc1 hc2 hc3 hc' g' hg' w hw hpos lam hlam ?_ τ
  intro σ
  refine wm_of_wm_word b w w₀ g' hw hw₀ hcop ?_ σ
  intro σ'
  simpa [hw₀] using h2 b σ'

/-! ### (E) Assembly -/

/-- **(E)** The per-coset `S`-law (statement of `cosetDensity_inverted_other` unfolded), from (A1), (B1), (D1), (D2):
`Φ_c(Sτ) = w(Sτ)·coeff_c·J_w(σ)·conj(s(τ))·⟨P_cρ(w)A(σ), S B(τ)⟩ = … lam … = Φ_{c'}(τ)`, `σ = M_{c'}τ`. -/
theorem coset_S_law {b : Bool} {A B : VecFun N} (hA : IsWeil N b A) (hB : IsWeil N b B)
    (c : Coset p) (hc1 : c ≠ .dil) (hc2 : c ≠ .shift 0) (hc3 : c ≠ .twist 0) (τ : ℍ) :
    (weight b (TernaryThetaFourierInversion.inverted τ) : ℂ) *
        ∑ r, Coset.coeff p b c * A (Coset.perm p N h c r)
          (Coset.point p N c (TernaryThetaFourierInversion.inverted τ)) *
          star (B r (TernaryThetaFourierInversion.inverted τ)) =
      (weight b τ : ℂ) * ∑ r, Coset.coeff p b (Coset.act p N h ModularGroup.S c) *
          A (Coset.perm p N h (Coset.act p N h ModularGroup.S c) r)
            (Coset.point p N (Coset.act p N h ModularGroup.S c) τ) * star (B r τ) := by
  obtain ⟨g0, hg0⟩ := Coset.act_spec p N h ModularGroup.S c
  set c' := Coset.act p N h ModularGroup.S c with hc'
  -- choose the representative with positive lower-left entry
  obtain ⟨g', hg', hpos⟩ : ∃ g' : SL(2, ℤ),
      (∀ τ : ℍ, Coset.point p N c (ModularGroup.S • τ) = g' • Coset.point p N c' τ) ∧ 0 < g' 1 0 := by
    have hne : g0 1 0 ≠ 0 := by
      have hp0 := (Fact.out : p.Prime).pos
      rcases coset_lowerLeft p h c c' hc1 hc2 hc3 hc' g0 hg0 with h1 | h1 <;>
        intro h0 <;> rw [h0] at h1 <;> simp at h1 <;> first | omega | (have := pow_pos hp0 2; omega)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨-g0, fun τ => ?_, ?_⟩
      · rw [hg0 τ, ModularGroup.SL_neg_smul]
      · simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]; omega
    · exact ⟨g0, hg0, hgt⟩
  obtain ⟨w, hw⟩ := exists_word g'
  obtain ⟨lam, hlamdef, -, hlam⟩ := coset_intertwine p h (epsOf b) (by cases b <;> simp [epsOf]) c c' hc1 hc2 hc3
    hc' g' hg' w hw
  rw [if_pos (hw ▸ hpos), mul_one] at hlamdef
  have hph := coset_phase_general p h b c c' hc1 hc2 hc3 hc' g' hg' w hw hpos lam hlamdef τ
  set σ := Coset.point p N c' τ with hσ
  have hpt : Coset.point p N c (TernaryThetaFourierInversion.inverted τ) = wordMat w • σ := by
    rw [hw, ← hg', TernaryThetaFourierInversion.inverted_eq_S]
  have hsum := hlam (fun s => A s σ) (hA.fixed σ) (isWeil_parity hA σ) (fun s => B s τ) (hB.fixed τ)
    (isWeil_parity hB τ)
  have e1 : ∀ r, Coset.coeff p b c * A (Coset.perm p N h c r)
        (Coset.point p N c (TernaryThetaFourierInversion.inverted τ)) *
        star (B r (TernaryThetaFourierInversion.inverted τ)) =
      Coset.coeff p b c * wordJ N b w σ * star (sFactor N b τ) *
        (wordRho N w (fun s => A s σ) (Coset.perm p N h c r) * star (S N (fun s => B s τ) r)) := by
    intro r
    rw [hpt, isWeil_word hA, hB.inverted, star_mul']
    ring
  have e2 : ∀ r, Coset.coeff p b c' * A (Coset.perm p N h c' r) σ * star (B r τ) =
      Coset.coeff p b c' * (A (Coset.perm p N h c' r) σ * star (B r τ)) := fun r => by ring
  simp_rw [e1, e2]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum]
  linear_combination (∑ u, A (Coset.perm p N h c' u) σ * star (B u τ)) * hph

end Weil
end DirichletWeylBound.POS.Equiv
