module

public import LeanEval.FiveTransitive.HRc5
public import LeanEval.FiveTransitive.HeisCtr
public import LeanEval.FiveTransitive.HeisCtr2

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

namespace HRc

variable {K F I : Type} [Group K] [Field F] [DecidableEq I] (D : HRc K F I)
  [Fintype I] [Fintype F] [Finite K]

theorem Z_card : Nat.card D.Z = Fintype.card F := by
  change Nat.card D.z.range = _
  rw [← Nat.card_congr (MonoidHom.ofInjective D.hz).toEquiv,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative F ≃ F), Nat.card_eq_fintype_card]

/-- **Orbit bound for a char-`p` root-datum radical with central root groups.** -/
theorem orbit_bound {p : ℕ} [Fact p.Prime] [CharP F p] {Ω : Type} [Finite Ω] [MulAction K Ω]
    (Dg L : Subgroup K) (Rr : ℕ)
    (hcard : Nat.card D.E = Fintype.card F ^ (Fintype.card I + 1))
    (hLD : L ≤ Dg)
    (hDE : ∀ d ∈ Dg, HeisCtr.cj d D.E = D.E) (hDA : ∀ d ∈ Dg, HeisCtr.cj d D.A = D.A)
    (hDZ : ∀ d ∈ Dg, HeisCtr.cj d D.Z = D.Z)
    (hconj : ∀ Z0 : Subgroup K, Z0 ≤ D.Z → Z0 ≠ D.Z →
      Nat.card Z0 ≤ Nat.card (Set.range fun d : Dg => HeisCtr.cj d.1 Z0))
    (hLZ : ∀ l ∈ L, ∀ z ∈ D.Z, l * z * l⁻¹ = z)
    (hL : ∀ N : Subgroup K, N ≤ L → N ≠ L → Rr ≤ N.relIndex L)
    (hirr : ∀ Z0 : Subgroup K, Z0 ≤ D.Z → Z0 ≠ D.Z → ∀ S : Subgroup K, S ≤ D.E →
      (∀ s ∈ S, ∀ s' ∈ S, ⁅s, s'⁆ ∈ Z0) → (∀ l ∈ L, HeisCtr.cj l (S ⊔ D.A) = S ⊔ D.A) → S ≤ D.A)
    (hRM : Rr ≤ Fintype.card F ^ (D.nP / 2))
    (hfaith : ∀ g : K, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, Fintype.card F * Fintype.card F ^ (D.nP / 2) * Rr ≤ (MulAction.orbit K y).ncard := by
  obtain ⟨t, ht⟩ := D.card_even_P
  have h2t : D.nP / 2 = t := by omega
  refine HeisCtr.orbit_bound D.E D.A D.Z Dg L (Fintype.card F) (Fintype.card F ^ (D.nP / 2)) Rr
    D.Z_le_A D.A_le_E hLD hDE hDA hDZ
    (fun a ha b hb => by simpa [commutatorElement_def] using D.hEZ a ha b hb)
    (fun e he z hz => by
      have := (D.central e he z hz).eq
      rw [this]; group)
    D.Z_card Fintype.one_lt_card ?_ ?_ hconj hLZ hL ?_ hRM hfaith
  · rw [← D.card_ker_mul, h2t, mul_assoc, ← pow_add, ht]
  · intro Z0 hZ0 hne S hS hc
    exact D.hiso_bound (p := p) Z0 S hZ0 hne hS (fun a ha b hb => by simpa [commutatorElement_def] using hc a ha b hb)
  · intro Z0 hZ0 hne S hS hc hst
    exact hirr Z0 hZ0 hne S hS (fun a ha b hb => by simpa [commutatorElement_def] using hc a ha b hb) hst

/-- **No-Levi version:** orbit `≥ q * q^(nP/2)`. -/
theorem orbit_bound_noL {p : ℕ} [Fact p.Prime] [CharP F p] {Ω : Type} [Finite Ω] [MulAction K Ω]
    (Dg : Subgroup K)
    (hcard : Nat.card D.E = Fintype.card F ^ (Fintype.card I + 1))
    (hDE : ∀ d ∈ Dg, HeisCtr.cj d D.E = D.E) (hDA : ∀ d ∈ Dg, HeisCtr.cj d D.A = D.A)
    (hDZ : ∀ d ∈ Dg, HeisCtr.cj d D.Z = D.Z)
    (hconj : ∀ Z0 : Subgroup K, Z0 ≤ D.Z → Z0 ≠ D.Z →
      Nat.card Z0 ≤ Nat.card (Set.range fun d : Dg => HeisCtr.cj d.1 Z0))
    (hZnf : ∃ y : Ω, D.Z ⊓ MulAction.stabilizer K y ≠ D.Z) :
    ∃ y : Ω, Fintype.card F * Fintype.card F ^ (D.nP / 2) ≤ (MulAction.orbit K y).ncard := by
  obtain ⟨t, ht⟩ := D.card_even_P
  have h2t : D.nP / 2 = t := by omega
  refine HeisCtr.orbit_bound_noL D.E D.A D.Z Dg (Fintype.card F) (Fintype.card F ^ (D.nP / 2))
    D.Z_le_A D.A_le_E hDE hDA hDZ
    (fun a ha b hb => by simpa [commutatorElement_def] using D.hEZ a ha b hb)
    (fun e he z hz => by
      have := (D.central e he z hz).eq
      rw [this]; group)
    D.Z_card Fintype.one_lt_card ?_ ?_ hconj hZnf
  · rw [← D.card_ker_mul, h2t, mul_assoc, ← pow_add, ht]
  · intro Z0 hZ0 hne S hS hc
    exact D.hiso_bound (p := p) Z0 S hZ0 hne hS (fun a ha b hb => by simpa [commutatorElement_def] using hc a ha b hb)

end HRc

end CFSG.Applications.LeanEval.FiveTransitive
