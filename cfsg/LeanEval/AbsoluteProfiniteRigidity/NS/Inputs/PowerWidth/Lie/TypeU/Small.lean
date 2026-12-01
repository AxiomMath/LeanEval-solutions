module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeU.SmallEven
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeU.SmallOdd
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.QSUCat
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LieOut.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Odd.Transport

/-! # Type ²A, PSU_3, PSU_4, PSU_5 over large fields (node `pw-lie-u`, small ranks)

`SU_4 ≅ UH σ (Fin 2)`, `SU_3 ≅ UHo σ (Fin 1)`, `SU_5 ≅ UHo σ (Fin 2)` (`SmallEven`, `SmallOdd`): a Levi element
of `SL_k(K)` (`sl_powWidth`) times at most 9 radical elements, each a `p`-element (`p ∤ q`) or a product of 2
`q`-th powers via the fixed scalar torus element (`|Fix σ| = p^f` large). -/

public section

namespace NikolovSegal.PowerWidth

open CFSG.ClassicalGroups.Unitary CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary
  NikolovSegal.Quasisimple.Width.SU

section uh

variable {K : Type} [Field K] [Fintype K] {p f : ℕ} [Fact p.Prime] [CharP K p]

theorem fixedScalar_aux (hK : Nat.card K = (p ^ f) ^ 2) {q Ksc : ℕ} (hq : 0 < q) (hpq : p ∣ q)
    (H : ∀ p f : ℕ, p.Prime → p ∣ q → Ksc < p ^ f → ∃ e : ℕ, e ∣ p ^ f - 1 ∧ Nat.Coprime e q ∧ 2 < e)
    (hKsc : Ksc < p ^ f) :
    ∃ l : Kˣ, (unitaryInvolution K p f) (l : K) = l ∧ Nat.Coprime (orderOf l) q ∧ (l : K) ^ 2 ≠ 1 := by
  obtain ⟨l, h1, h2, h3⟩ := exists_fixed_scalar (K := K) (p := p) (f := f)
    (by rw [← Nat.card_eq_fintype_card]; exact hK) hq hpq H hKsc
  exact ⟨l, by rw [unitaryInvolution_apply]; exact h1, h2, h3⟩

theorem uh_small (hK : Nat.card K = (p ^ f) ^ 2) {q Ksc : ℕ} (hq : 0 < q)
    (H : ∀ p f : ℕ, p.Prime → p ∣ q → Ksc < p ^ f → ∃ e : ℕ, e ∣ p ^ f - 1 ∧ Nat.Coprime e q ∧ 2 < e)
    (hKsc : Ksc < p ^ f) (m : ℕ) (hsl : PowWidthLE (Matrix.SpecialLinearGroup (Fin (m + 1)) K) q 32) :
    PowWidthLE (UH (unitaryInvolution K p f) (Fin (m + 1))) q 50 := by
  have hσ := isUnitaryInvolution_unitaryInvolution (p := p) (f := f) hK
  by_cases hpq : p ∣ q
  · obtain ⟨l, hσl, hord, hl2⟩ := fixedScalar_aux hK hq hpq H hKsc
    exact (uh_powWidth_of_rad hσ hsl (fun S => uPl_isPowProd_two hσ l hσl hord hl2 S)
      (fun S => lMi_isPowProd_two hσ l hσl hord hl2 S)).mono (by norm_num)
  · exact (uh_powWidth_of_rad (w := 1) hσ hsl
      (fun S => isPowProd_one_of_pow_sq Fact.out hpq (uPl_pow_sq S))
      (fun S => isPowProd_one_of_pow_sq Fact.out hpq (lMi_pow_sq S))).mono (by norm_num)

theorem uho_small (hK : Nat.card K = (p ^ f) ^ 2) {q Ksc : ℕ} (hq : 0 < q)
    (H : ∀ p f : ℕ, p.Prime → p ∣ q → Ksc < p ^ f → ∃ e : ℕ, e ∣ p ^ f - 1 ∧ Nat.Coprime e q ∧ 2 < e)
    (hKsc : Ksc < p ^ f) (m : ℕ) (hsl : PowWidthLE (Matrix.SpecialLinearGroup (Fin (m + 1)) K) q 32) :
    PowWidthLE (UHo (unitaryInvolution K p f) (Fin (m + 1))) q 50 := by
  have hσ := isUnitaryInvolution_unitaryInvolution (p := p) (f := f) hK
  by_cases hpq : p ∣ q
  · obtain ⟨l, hσl, hord, hl2⟩ := fixedScalar_aux hK hq hpq H hKsc
    exact (uho_powWidth_of_rad hσ hsl (fun x hx => rho_isPowProd_two hσ l hσl hord hl2 hx)
      (fun x hx => lam_isPowProd_two hσ l hσl hord hl2 hx)).mono (by norm_num)
  · exact (uho_powWidth_of_rad (w := 1) hσ hsl
      (fun x hx => isPowProd_one_of_pow_sq Fact.out hpq (rho_pow_sq hσ x hx))
      (fun x hx => isPowProd_one_of_pow_sq Fact.out hpq (lam_pow_sq hσ x hx))).mono (by norm_num)

end uh

theorem carrier_small {D G : Type} [Group D] [Group G] {K : Type} [Field K] {p f n q h : ℕ}
    (eS : G ≃* CFSG.Open.StatedSU n (p ^ f) K) (hG : PowWidthLE G q h)
    (e : D ≃* CFSG.Open.StatedProj (CFSG.Open.StatedSU n (p ^ f) K)) : PowWidthLE D q h := by
  have h1 : PowWidthLE (CFSG.Open.StatedSU n (p ^ f) K) q h := PowWidthLE.of_mulEquiv eS hG
  have h2 : PowWidthLE (CFSG.Open.StatedProj (CFSG.Open.StatedSU n (p ^ f) K)) q h :=
    PowWidthLE.of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _) h1
  exact PowWidthLE.of_mulEquiv e.symm h2

open TauCeti in
theorem typeUsmall_powWidth (q : ℕ) (hq : 0 < q) : ∃ h : ℕ, LieGoodOutside q h
    (fun i => ∃ r q', i = .twistedA r q' ∧ r ≤ 4) := by
  obtain ⟨m₁, K₁, hsl⟩ := sl_powWidth q hq
  obtain ⟨Ksc, hsc⟩ := exists_coprime_dvd_large q 2 hq
  set KK := max (K₁ 1) (max (K₁ 2) Ksc) with hKK
  let T : Set (ℕ × PrimePower) := Set.Iic 4 ×ˢ {q' | q'.card ≤ KK}
  have hT : T.Finite := (Set.finite_Iic 4).prod (Quasisimple.LieOut.finite_primePower KK)
  refine ⟨50, (fun x : ℕ × PrimePower => LieTypeIndex.twistedA x.1 x.2) '' T, hT.image _,
    fun d hF hdE => ?_⟩
  obtain ⟨r, q', hd, hr⟩ := hF
  have hnot : ¬ q'.card ≤ KK := fun h => hdE ⟨(r, q'), ⟨hr, h⟩, hd.symm⟩
  obtain ⟨K, _, _, p, f, _, _, hK, hpf, ⟨e⟩⟩ := Quasisimple.LargeField.U.bridgeTwA d r q' hd
  have hfo : d.fieldOrder = q'.card := by
    obtain ⟨d0, hv⟩ := d
    simp only at hd
    subst hd
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_twistedA, PrimePower.card_def]
  have hpf2 : KK < p ^ f := by omega
  have hr2 : 2 ≤ r := by
    have := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 d.2).1
    rw [hd] at this
    omega
  haveI : Fintype K := Fintype.ofFinite K
  have hK' : Nat.card K = (p ^ f) ^ 2 := hK
  have hKc : KK < Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, hK']
    nlinarith
  have hH : ∀ n, (K₁ n ≤ KK) → PowWidthLE (Matrix.SpecialLinearGroup (Fin n) K) q 32 :=
    fun n hn => hsl n K (Or.inr (Or.inr (by omega)))
  have h1 := hH 1 (by omega)
  have h2 := hH 2 (by omega)
  have hσ := fun (n : ℕ) => equivStatedSU hK' n
  interval_cases r
  · -- SU_3
    exact carrier_small ((uhoEquivSU (unitaryInvolution K p f) 1).trans (equivStatedSU hK' (1 + 1 + 1)))
      (uho_small hK' hq hsc (by omega) 0 h1) e
  · -- SU_4
    exact carrier_small ((uhEquivSU (unitaryInvolution K p f) 2).trans (equivStatedSU hK' (2 + 2)))
      (uh_small hK' hq hsc (by omega) 1 h2) e
  · -- SU_5
    exact carrier_small ((uhoEquivSU (unitaryInvolution K p f) 2).trans (equivStatedSU hK' (2 + 1 + 2)))
      (uho_small hK' hq hsc (by omega) 1 h2) e

end NikolovSegal.PowerWidth
