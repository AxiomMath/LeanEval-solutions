module

public import LeanEval.Ore.Sporadic.B.P7K.Main

/-!
# P7K: every nontrivial 2-element of `⟨s⟩` is conjugate to one of 12 representatives
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.P7K

open CFSG.LeanEval.Ore.CertKitBig Equiv

theorem ror_not_two_pow : ∀ c < 27, 13 ≤ c → ROR.getD c 0 ≤ 14 ∧ ROR.getD c 0 ≠ 1 ∧
    ROR.getD c 0 ≠ 2 ∧ ROR.getD c 0 ≠ 4 ∧ ROR.getD c 0 ≠ 8 := by
  decide +kernel

theorem two_pow_le_fourteen {o : ℕ} (hk : ∃ k, o = 2 ^ k) (h14 : o ≤ 14) :
    o = 1 ∨ o = 2 ∨ o = 4 ∨ o = 8 := by
  obtain ⟨k, rfl⟩ := hk
  have hk4 : k < 4 := by
    by_contra hc
    have hc4 : 4 ≤ k := by omega
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hc4
    omega
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl | rfl | rfl <;> simp

variable {s : Fin 5 → P 80640}

theorem p7K_two_cover (hc : Chk) (hs : ∀ i : Fin 5, ∀ x < 80640, app (s i) x = LtN i x)
    (hle : Nat.card (GpS s) ≤ 80640) :
    ∃ r : Fin 12 → P 80640, (∀ j, r j ∈ GpS s) ∧ (∀ j, app (r j) 0 = WPTS.getD j 0) ∧
      (∀ g ∈ GpS s, g ≠ 1 → (∃ k : ℕ, orderOf g = 2 ^ k) →
        ∃ j, ∃ y ∈ GpS s, y * g * y⁻¹ = r j) := by
  obtain ⟨r, hmem, hpt, hord, hone, hcov, -⟩ := p7K_main hc hs hle
  refine ⟨fun j => r ⟨j, by omega⟩, fun j => hmem _, fun j => hpt j, ?_⟩
  intro g hg hg1 ⟨k, hk⟩
  obtain ⟨c, y, hy, hyg⟩ := hcov g hg
  have hord' : orderOf (r c) = orderOf g := by
    rw [← hyg]
    exact (MulAut.conj y).orderOf_eq g
  have hc' : ROR.getD c 0 = 2 ^ k := by rw [← hord c, hord', hk]
  by_cases hc12 : (c : ℕ) < 12
  · exact ⟨⟨c, hc12⟩, y, hy, hyg⟩
  · exfalso
    by_cases h12 : (c : ℕ) = 12
    · have : c = ⟨12, by omega⟩ := Fin.ext h12
      rw [this, hone] at hyg
      apply hg1
      have : g = y⁻¹ * 1 * y := by rw [← hyg]; group
      simpa using this
    · have h13 : 13 ≤ (c : ℕ) := by omega
      obtain ⟨h14, h1, h2, h4, h8⟩ := ror_not_two_pow c c.2 h13
      rcases two_pow_le_fourteen ⟨k, hc'⟩ h14 with h | h | h | h <;> contradiction

end CFSG.LeanEval.Ore.P7K
