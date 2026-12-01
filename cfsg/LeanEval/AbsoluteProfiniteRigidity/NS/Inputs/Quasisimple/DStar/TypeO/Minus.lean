module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeO.Plus
public import CFSG.LieType.Steinberg.CentralExt.POmegaMinusMultiplier
public import CFSG.LieType.Steinberg.CentralExt.SpinMinusFour
public import CFSG.LieType.Steinberg.CentralExt.SpinMinusCentrallyClosed
public import CFSG.LieType.Steinberg.CentralExt.OrthogonalTwoMultiplier
public import CFSG.Adapters.TauCetiLieModels

/-!
# `δ*`, type ²D (`PΩ⁻_{2n}(K)`): node `qs-dstar-typeO-minus`
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeO

open CFSG.Assembly.LowTwoRank CFSG.LieType.Universal.Spin CFSG.LieType.Universal.Spin.Twisted
  CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Steinberg.CentralExt.SpinMinusClosed CliffordAlgebra
  NikolovSegal.Quasisimple.DStar NikolovSegal.Quasisimple.DStar.TypeU CFSG.Open
open scoped commutatorElement

variable {K : Type} [Field K] [Finite K] {n : ℕ} {b c : K}

/-- `gcd(4, q^n + 1) = 2` unless `n` odd and `q ≡ 3 (4)` (for `q` odd) -/
theorem gcd_four_pow_add_one_eq_two {q : ℕ} (hq : q % 2 = 1) (h : ¬(Odd n ∧ q % 4 = 3)) :
    Nat.gcd 4 (q ^ n + 1) = 2 := by
  have h2 : (q ^ n + 1) % 2 = 0 := by
    have : q ^ n % 2 = 1 := by rw [Nat.pow_mod, hq]; simp
    omega
  have h4 : (q ^ n + 1) % 4 = 2 := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
    · have : q ^ n % 4 = 1 := by
        rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
        have hq4 : q ^ 2 % 4 = 1 := by
          have : q % 4 = 1 ∨ q % 4 = 3 := by omega
          rcases this with h | h <;> simp [Nat.pow_mod, h]
        rw [hq4]; simp
      omega
    · have hq4 : q % 4 = 1 := by
        have : q % 4 = 1 ∨ q % 4 = 3 := by omega
        rcases this with h' | h'
        · exact h'
        · exact absurd ⟨ho, h'⟩ h
      have : q ^ n % 4 = 1 := by rw [Nat.pow_mod, hq4]; simp
      omega
  rw [Nat.gcd_rec]
  have : (q ^ n + 1) % 4 = 2 := h4
  rw [this]
  norm_num

theorem typeMinus_leaf0 (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hn : 4 ≤ n) (h2 : (2 : K) ≠ 0)
    {p f : ℕ} (hK : Nat.card K = p ^ f) (hK3 : 3 ≤ Nat.card K)
    (hgcd : Nat.gcd 4 ((p ^ f) ^ n + 1) = 2)
    {S : Type} [Group S] [Finite S] (hperf : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* StatedProj (StatedOmega (StatedQuadMinus n K b c))) :
    CentralGen S := by
  set q := spinToStatedProj (quadMinus n K b c) (range_spinMatrix_quadMinus hn hirr)
  obtain ⟨hq, hker1, hker⟩ := spinToStatedProj_quadMinus (K := K) (b := b) (c := c) hn hirr
  have hQ : quadMinus n K b c ≠ 0 := (nondegenerate_quadMinus_of_finite n K hirr).ne_zero
  haveI : Invertible (2 : K) := invertibleOfNonzero h2
  haveI : Finite (spinGroup (quadMinus n K b c)) :=
    CFSG.LieType.Steinberg.finite_spinGroup_of_ker _ (coe_ker_spinMatrix_quadMinus hirr)
  have h3 : 3 ≤ n - 1 := by omega
  obtain ⟨x, y, hxy⟩ := negOne_commutator_pairs
    (P1 := minusPair K b c (⟨0, by omega⟩ : Fin (n - 1))) (P2 := minusPair K b c ⟨1, by omega⟩)
    (P3 := minusPair K b c ⟨2, by omega⟩)
    (minusPair_orth (by simp [Fin.ext_iff])) (minusPair_orth (by simp [Fin.ext_iff]))
    (minusPair_orth (by simp [Fin.ext_iff])) hQ
  have hcard : Nat.card (scalarSpinM n K b c) = 2 :=
    (card_scalarSpinM hirr hn hK).1.trans hgcd
  have hNcen : CliffordAlgebra.spinGroup.negOne (quadMinus n K b c) hQ ∈
      Subgroup.center (spinGroup (quadMinus n K b c)) := negOne_mem_center hQ
  have hNsc : CliffordAlgebra.spinGroup.negOne (quadMinus n K b c) hQ ∈ scalarSpinM n K b c :=
    negOneM_mem_scalarSpinM
  have hle : scalarSpinM n K b c ≤ Subgroup.zpowers
      (CliffordAlgebra.spinGroup.negOne (quadMinus n K b c) hQ) :=
    le_zpowers_of_card_two hcard hNsc (negOneM_ne_one h2) (negOneM_mul_self)
  have hsec : ∀ (E : Type) [Group E] [Finite E] (π : E →* spinGroup (quadMinus n K b c)),
      Function.Surjective π → π.ker ≤ Subgroup.center E →
        ∃ s : spinGroup (quadMinus n K b c) →* E, ∀ g, π (s g) = g := by
    intro E _ _ π hπ hcen
    by_cases h4 : 4 ≤ Nat.card K
    · exact spinMinus_exists_section_of_central hirr hn h4 hπ hcen
    · exact spinMinus_three_exists_section_of_central' hirr (by omega) hn hπ hcen
  refine exists_gen_of_cover hperf q hq hker.le hsec e x y (hxy ▸ hNcen) ?_
  rw [hxy]
  intro z hz
  have h := hz
  rw [hker1] at h
  exact hle h

universe u

/-- (`qs-dstar-typeO-minus`) The leaf for `PΩ⁻_{2n}(K)`, outside the case `n` odd, `q ≡ 3 (4)`
(centre `ℤ/4`). -/
theorem typeMinus_leaf (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hn : 4 ≤ n)
    {p f : ℕ} [Fact p.Prime] (hK : Nat.card K = p ^ f)
    (hgap : ¬(Odd n ∧ (p ^ f) % 4 = 3))
    {S : Type u} [Group S] [Finite S] (hperf : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* StatedProj (StatedOmega (StatedQuadMinus n K b c))) :
    CentralGen S := by
  by_cases h2 : (2 : K) = 0
  · -- even characteristic
    have hev : Even (p ^ f) := by
      rw [← hK]; exact CFSG.LieType.Steinberg.CentralExt.SpinTorus.two_eq_zero_iff_even_card.1 h2
    have hgcd : Nat.gcd 4 ((p ^ f) ^ n + 1) = 1 := by
      have : Odd ((p ^ f) ^ n + 1) := by
        have h0 : Even ((p ^ f) ^ n) := (Nat.even_pow.2 ⟨hev, by omega⟩)
        exact h0.add_one
      have h4 : Nat.Coprime 4 ((p ^ f) ^ n + 1) := by
        apply Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 this)
      exact h4
    have hM : Nat.card (griessHopfMultiplier
        (StatedProj (StatedOmega (StatedQuadMinus n K b c)))) = 1 := by
      by_cases h4 : 4 ≤ Nat.card K
      · obtain ⟨-, ⟨eM⟩⟩ := pomegaMinus_hopfMultiplier hn hirr hK h4
        rw [Nat.card_congr eM.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hgcd]
      · have hK2 : Nat.card K = 2 := by
          haveI := Fintype.ofFinite K
          have hp2 : 2 ≤ Nat.card K := by
            rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
          have hev' := Nat.even_iff.1 hev
          have h3 : Nat.card K ≠ 3 := by
            intro h3; rw [h3] at hK; omega
          omega
        obtain ⟨-, ⟨eM⟩⟩ := CFSG.LieType.Steinberg.CentralExt.OrthogonalTwo.pomegaMinus_two_hopfMultiplier
          hn hirr hK hK2
        rw [Nat.card_congr eM.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hgcd]
    exact centralGen_of_hopf_card_one hperf e hM
  · have hodd : (p ^ f) % 2 = 1 := by
      haveI := Fintype.ofFinite K
      have hc : ringChar K ≠ 2 := fun h => h2 (by
        have : ((2 : ℕ) : K) = 0 := by rw [← h]; exact ringChar.Nat.cast_ringChar
        exact_mod_cast this)
      rw [← hK, Nat.card_eq_fintype_card]; exact FiniteField.odd_card_of_char_ne_two hc
    have hgcd := gcd_four_pow_add_one_eq_two (n := n) hodd hgap
    have hK3 : 3 ≤ Nat.card K := by
      haveI := Fintype.ofFinite K
      have : 2 ≤ Nat.card K := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
      have h2' : Nat.card K ≠ 2 := by
        intro h; rw [h] at hK; omega
      omega
    refine centralGen_reduce hperf e fun T _ _ hT eT => ?_
    exact typeMinus_leaf0 hirr hn h2 hK hK3 hgcd hT eT

theorem typeTwistedD_leaf_catalog (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.twistedD r q).Valid) (hr : 4 ≤ r)
    (hgap : ¬(Odd r ∧ (q.p ^ q.exponent) % 4 = 3))
    {S : Type u} [Group S] [Finite S] (hperf : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* TauCeti.ValidLieTypeIndex.Group ⟨.twistedD r q, hv⟩) :
    CentralGen S := by
  have hm := CFSG.Models.lieModel_twistedD r q hv (MulEquiv.refl _)
  rcases hm.2 with ⟨⟨hp, hf, hn⟩, K, _, _, hK, b, c, hirr, ⟨φ⟩⟩ | ⟨h0, -⟩
  · haveI : Fact q.p.Prime := ⟨hp⟩
    exact typeMinus_leaf hirr hr hK hgap hperf (e.trans φ)
  · omega

end NikolovSegal.Quasisimple.DStar.TypeO
