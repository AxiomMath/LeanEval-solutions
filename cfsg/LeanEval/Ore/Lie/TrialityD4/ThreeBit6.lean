module

public import LeanEval.Ore.Lie.TrialityD4.ThreeBit5

/-!
# ³D₄(3) bit route: arithmetic of `F₃`, `F₂₇` (norm, units)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.RootSystem CFSG.LieType.Universal

theorem units_pm_one_card3 {F : Type} [Field F] [Finite F] (hk : Nat.card F = 3) (u : Fˣ) :
    u = 1 ∨ u = -1 := by
  haveI : Fintype F := Fintype.ofFinite _
  have hc : Fintype.card F = 3 := by rw [← Nat.card_eq_fintype_card]; exact hk
  have h2 : (u : F) ^ 2 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one (u : F) u.ne_zero
    rwa [hc] at this
  have h3 : (u : F) * u = 1 := by rw [← sq]; exact h2
  rcases mul_self_eq_one_iff.1 h3 with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)

variable {K : Type} [Field K] [Finite K] {σ : K →+* K}

/-- the norm `w · σ w · σ² w` -/
@[expose] def Nm (σ : K →+* K) (w : K) : K := w * σ w * σ (σ w)

theorem Nm_mul (w w' : K) : Nm σ (w * w') = Nm σ w * Nm σ w' := by
  simp only [Nm, map_mul]; ring

theorem pow26 (hcard : Nat.card K = 27) (w : Kˣ) : (w : K) ^ 26 = 1 := by
  haveI : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = 27 := by rw [← Nat.card_eq_fintype_card]; exact hcard
  have := FiniteField.pow_card_sub_one_eq_one (w : K) w.ne_zero
  rwa [hc] at this

theorem Nm_eq (hFr : ∀ c, σ c = c ^ 3) (w : K) : Nm σ w = w ^ 13 := by
  simp only [Nm, hFr]; ring

theorem Nm_sq (hFr : ∀ c, σ c = c ^ 3) (hcard : Nat.card K = 27) (w : Kˣ) :
    Nm σ w * Nm σ w = 1 := by
  rw [Nm_eq hFr, ← pow_add]
  exact pow26 hcard w

theorem Nm_pm (hFr : ∀ c, σ c = c ^ 3) (hcard : Nat.card K = 27) (w : Kˣ) :
    Nm σ w = 1 ∨ Nm σ w = -1 := mul_self_eq_one_iff.1 (Nm_sq hFr hcard w)

/-- an element of norm `-1`, when `-1 ≠ 1` -/
theorem exists_Nm_neg_one (hFr : ∀ c, σ c = c ^ 3) (hcard : Nat.card K = 27)
    (hne : (-1 : K) ≠ 1) : ∃ l : Kˣ, Nm σ l = -1 := by
  haveI : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = 27 := by rw [← Nat.card_eq_fintype_card]; exact hcard
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨g, ?_⟩
  rcases Nm_pm hFr hcard g with h | h
  · exfalso
    have h1 : (g : K) ^ 13 = 1 := by rw [← Nm_eq hFr]; exact h
    have h2 : g ^ 13 = 1 := Units.ext (by simpa using h1)
    have hord : orderOf g = 26 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg]
      rw [Nat.card_units, Nat.card_eq_fintype_card, hc]
    have := orderOf_dvd_of_pow_eq_one h2
    rw [hord] at this
    omega
  · exact h

end CFSG.LeanEval.Ore.TrialityD4Core
