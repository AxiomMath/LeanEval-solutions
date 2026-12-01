module

public import LeanEval.FiveTransitive.LieCGeoDefs
public import LeanEval.FiveTransitive.LieCGeoIso
public import LeanEval.FiveTransitive.LieCGeoIrr
public import LeanEval.FiveTransitive.LieCGeoBur

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.SpGeo

open Matrix MulAction CFSG.Open CFSG.Applications.LeanEval.FiveTransitive.SpClass

set_option synthInstance.maxHeartbeats 200000

theorem card_odd_of_two_ne_zero {K : Type} [Field K] [Finite K] (h2 : (2 : K) ≠ 0) :
    Odd (Nat.card K) := by
  letI : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, ← Nat.not_even_iff_odd]
  intro hev
  have h : ringChar K = 2 := FiniteField.even_card_iff_char_two.mpr (Nat.even_iff.mp hev)
  haveI : CharP K 2 := by
    rw [← h]; exact ringChar.charP K
  exact h2 (by simpa using CharP.cast_eq_zero K 2)

/-- Assembly: `sp_orbit_bound` from the geometry lemmas of `LieCGeoDefs.lean` and `heis2R_orbit_bound`. -/
theorem sp_orbit_bound {K : Type} [Field K] [Finite K] (h2 : (2 : K) ≠ 0) (k : ℕ) (hk : 1 ≤ k)
    {Ω : Type} [Finite Ω] [MulAction (StatedSp (k + 1) K) Ω]
    (hfaith : ∀ g : StatedSp (k + 1) K,
      (g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val *ᵥ e0 k K = e0 k K →
      (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, (Nat.card K + 1) * Nat.card K ^ k ≤ (orbit (StatedSp (k + 1) K) y).ncard := by
  classical
  letI : MulAction ↥(P1g k K) Ω := MulAction.compHom Ω (P1g k K).subtype
  haveI : FaithfulSMul ↥(P1g k K) Ω := ⟨fun {m₁ m₂} h => by
    have hfix : vact k (m₁⁻¹ * m₂ : ↥(P1g k K)).1 (e0 k K) = e0 k K := (m₁⁻¹ * m₂ : ↥(P1g k K)).2
    have := hfaith (m₁⁻¹ * m₂ : ↥(P1g k K)).1 hfix (fun y => by
      show (m₁⁻¹ * m₂ : ↥(P1g k K)) • y = y
      rw [mul_smul, inv_smul_eq_iff]; exact (h y).symm)
    have h3 : (m₁⁻¹ * m₂ : ↥(P1g k K)) = 1 := Subtype.ext this
    exact inv_mul_eq_one.mp h3⟩
  haveI := E'_normal k (K := K)
  haveI := Z'_normal k (K := K)
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have hodd := card_odd_of_two_ne_zero h2
  have hMQ : Nat.card K ≤ Nat.card K ^ k := by
    calc Nat.card K = Nat.card K ^ 1 := (pow_one _).symm
      _ ≤ Nat.card K ^ k := Nat.pow_le_pow_right (by omega) hk
  obtain ⟨y, hy⟩ := heis2R_orbit_bound (Ω := Ω) (E' k K) (Z' k K) (Z'_le_E' k) (Nat.card K)
    (Nat.card K ^ k) (card_Z' k) hq ((Nat.card K + 1) / 2) (by omega) (by omega) (card_E' k) hMQ
    (hEZ' k) (hcentral' k) (hiso'' k h2) (hirr'' k h2 hk) (hL'' k h2 hk)
  refine ⟨y, le_trans ?_ ((Set.ncard_le_ncard ?_ (Set.toFinite _)).trans' hy)⟩
  · obtain ⟨m, hm⟩ := hodd
    have : 2 * ((Nat.card K + 1) / 2) = Nat.card K + 1 := by omega
    rw [this]
  · rintro _ ⟨g, rfl⟩
    exact ⟨g.1, rfl⟩

end CFSG.Applications.LeanEval.FiveTransitive.SpGeo
