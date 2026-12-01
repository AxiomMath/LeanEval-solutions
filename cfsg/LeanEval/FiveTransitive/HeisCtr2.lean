module

public import LeanEval.FiveTransitive.HeisCtr

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open MulAction

namespace HeisCtr

variable {K : Type} [Group K] {Ω : Type} [MulAction K Ω]

section Count

/-- **Heisenberg × central part orbit bound, no Levi factor:** orbit `≥ q * M`. -/
theorem orbit_bound_noL [Finite K] [Finite Ω]
    (E A Z D : Subgroup K) (q M : ℕ)
    (hZA : Z ≤ A) (hAE : A ≤ E)
    (hDE : ∀ d ∈ D, cj d E = E) (hDA : ∀ d ∈ D, cj d A = A) (hDZ : ∀ d ∈ D, cj d Z = Z)
    (hcomm : ∀ a ∈ E, ∀ b ∈ E, a * b * a⁻¹ * b⁻¹ ∈ Z)
    (hcent : ∀ e ∈ E, ∀ z ∈ Z, e * z * e⁻¹ = z)
    (hZc : Nat.card Z = q) (hq : 2 ≤ q)
    (hEc : Nat.card E = Nat.card A * M * M)
    (hiso : ∀ Z0 : Subgroup K, Z0 ≤ Z → Z0 ≠ Z → ∀ S : Subgroup K, S ≤ E →
      (∀ s ∈ S, ∀ s' ∈ S, s * s' * s⁻¹ * s'⁻¹ ∈ Z0) → Nat.card S ≤ M * Nat.card ↥(S ⊓ A))
    (hconj : ∀ Z0 : Subgroup K, Z0 ≤ Z → Z0 ≠ Z →
      Nat.card Z0 ≤ Nat.card (Set.range fun d : D => cj d.1 Z0))
    (hZnf : ∃ y : Ω, Z ⊓ stabilizer K y ≠ Z) :
    ∃ y : Ω, q * M ≤ (orbit K y).ncard := by
  classical
  have hZE : Z ≤ E := hZA.trans hAE
  obtain ⟨y, hy⟩ := hZnf
  refine ⟨y, ?_⟩
  set st := stabilizer K y with hst
  set S : Subgroup K := E ⊓ st with hS
  set Z0 : Subgroup K := Z ⊓ st with hZ0
  have hZ0Z : Z0 ≤ Z := inf_le_left
  have hSE : S ≤ E := inf_le_left
  have hcommS : ∀ s ∈ S, ∀ s' ∈ S, s * s' * s⁻¹ * s'⁻¹ ∈ Z0 := by
    intro s hs s' hs'
    refine ⟨hcomm s hs.1 s' hs'.1, ?_⟩
    exact st.mul_mem (st.mul_mem (st.mul_mem hs.2 hs'.2) (st.inv_mem hs.2)) (st.inv_mem hs'.2)
  have hSB := hiso Z0 hZ0Z hy S hSE hcommS
  have hB : (S ⊓ A) ⊓ Z = Z0 := by
    ext x
    simp only [Subgroup.mem_inf, hS, hZ0]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, _⟩, h3⟩; exact ⟨h3, h1⟩
    · rintro ⟨h3, h1⟩; exact ⟨⟨⟨hZE h3, h1⟩, hZA h3⟩, h3⟩
  have hBq := card_inf_le Z A (S ⊓ A) hZA inf_le_right
  rw [hB, hZc] at hBq
  -- the invariant
  have hτ : ∀ e ∈ E, ∀ z : Ω, tau E A Z (e • z) = tau E A Z z := fun e he z =>
    tau_E E A Z hZA hcomm hcent e he z
  have hrange : Set.range (fun d : D => tau E A Z (d.1 • y)) =
      Set.range (fun d : D => (cj d.1 Z0, cj d.1 (S ⊔ A))) := by
    congr 1
    funext d
    rw [tau_D E A Z D hDE hDA hDZ d.1 d.2 y]
  have hC1 := hconj Z0 hZ0Z hy
  obtain ⟨t, ht⟩ : Nat.card S ∣ Nat.card E := Subgroup.card_dvd_of_le hSE
  have hnS : 0 < Nat.card S := Nat.card_pos
  have hdivE : Nat.card E / Nat.card S = t := by
    rw [ht]; exact Nat.mul_div_cancel_left t hnS
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at hEc
      simp at hEc
      exact absurd hEc Nat.card_pos.ne'
    · exact h
  set a := Nat.card A with ha
  set nS := Nat.card S with hnSdef
  set nB := Nat.card ↥(S ⊓ A) with hnBdef
  set nZ := Nat.card Z0 with hnZdef
  have hnZpos : 0 < nZ := Nat.card_pos
  have hrng : Nat.card (Set.range fun d : D => (cj d.1 Z0, cj d.1 (S ⊔ A))) =
      Nat.card (Set.range fun d : D => tau E A Z (d.1 • y)) := by rw [hrange]
  have hEeq : nS * t = a * M * M := by rw [← hEc]; exact ht.symm
  have hn : nZ ≤ Nat.card (Set.range fun d : D => tau E A Z (d.1 • y)) := by
    rw [← hrng]
    refine hC1.trans ?_
    refine Nat.card_le_card_of_surjective
      (fun p : Set.range (fun d : D => (cj d.1 Z0, cj d.1 (S ⊔ A))) => (⟨p.1.1, ?_⟩ :
        Set.range fun d : D => cj d.1 Z0)) ?_
    · obtain ⟨d, hd⟩ := p.2
      exact ⟨d, by rw [← hd]⟩
    · rintro ⟨_, d, rfl⟩
      exact ⟨⟨_, d, rfl⟩, rfl⟩
  have hge := card_ge_of_types E D hDE (tau E A Z) hτ y nZ hn
  rw [hdivE] at hge
  have h1 : q * M ≤ nZ * t := by
    refine Nat.le_of_mul_le_mul_left ?_ hnS
    calc nS * (q * M) = (q * nS) * M := by ring
      _ ≤ (q * (M * nB)) * M := by gcongr
      _ = M * M * (nB * q) := by ring
      _ ≤ M * M * (nZ * a) := by gcongr
      _ = nZ * (a * M * M) := by ring
      _ = nZ * (nS * t) := by rw [hEeq]
      _ = nS * (nZ * t) := by ring
  exact h1.trans hge

end Count

end HeisCtr

end CFSG.Applications.LeanEval.FiveTransitive
