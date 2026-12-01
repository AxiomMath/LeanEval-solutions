module

public import LeanEval.Ore.Sporadic.B.P5A.HS2Inst
public import LeanEval.Ore.Sporadic.B.P5A.Words

/-!
# Pinning `Φ′(q)` from the conjugation action of `q` on generators (abstract)
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.P5A

open Subgroup

variable {Q S : Type*} [Group Q] [Group S]

/-- The action of `Φ′ q` on the image of a generator, from the action of `q`. -/
theorem pin_action (t : Q) (E : Subgroup Q) (Pg : Subgroup S) (ψ : E ≃* Pg)
    (Rg : Subgroup S) (Φ' : centralizer ({t} : Set Q) →* Rg)
    (hcompat : ∀ (c : centralizer ({t} : Set Q)) (x y : E), (y : Q) = c * x * (c : Q)⁻¹ →
      (ψ y : S) = (Φ' c : S) * (ψ x : S) * (Φ' c : S)⁻¹)
    (a b : Q) (ha : a ∈ E) (hb : b ∈ E) (a0 b0 : S)
    (hψa : (ψ ⟨a, ha⟩ : S) = a0) (hψb : (ψ ⟨b, hb⟩ : S) = b0)
    (q : centralizer ({t} : Set Q)) (x : E) (c0 : S) (hψx : (ψ x : S) = c0) (w : List Letter)
    (hx : (q : Q) * x * (q : Q)⁻¹ = evalW a b 1 w) :
    (Φ' q : S) * c0 * (Φ' q : S)⁻¹ = evalW a0 b0 1 w := by
  have hy : evalW a b 1 w ∈ E := evalW_mem E ha hb E.one_mem w
  have hcm := hcompat q x ⟨evalW a b 1 w, hy⟩ hx.symm
  have hmap : (ψ ⟨evalW a b 1 w, hy⟩ : S) = evalW a0 b0 1 w := by
    have h1 : (⟨evalW a b 1 w, hy⟩ : E) = evalW (⟨a, ha⟩ : E) ⟨b, hb⟩ 1 w := by
      apply Subtype.ext
      have := map_evalW E.subtype (⟨a, ha⟩ : E) ⟨b, hb⟩ 1 w
      simpa using this.symm
    rw [h1]
    have := map_evalW (Pg.subtype.comp ψ.toMonoidHom) (⟨a, ha⟩ : E) ⟨b, hb⟩ 1 w
    simpa [hψa, hψb] using this
  rw [← hψx, ← hcm, hmap]

/-- `Φ′(q) = u1` if `q` and `u1` induce the same action on the generators. -/
theorem pin_q (t : Q) (E : Subgroup Q) (Rg Pg : Subgroup S) (hPR : Pg ≤ Rg)
    (hcent : centralizer (Pg : Set S) = ⊥)
    (ψ : E ≃* Pg) (Φ' : centralizer ({t} : Set Q) →* Rg)
    (hcompat : ∀ (c : centralizer ({t} : Set Q)) (x y : E), (y : Q) = c * x * (c : Q)⁻¹ →
      (ψ y : S) = (Φ' c : S) * (ψ x : S) * (Φ' c : S)⁻¹)
    (a b : Q) (ha : a ∈ E) (hb : b ∈ E) (hgen : E = closure ({a, b} : Set Q))
    (q : centralizer ({t} : Set Q)) (u1 : Rg) (a0 b0 : S)
    (hψa : (ψ ⟨a, ha⟩ : S) = a0) (hψb : (ψ ⟨b, hb⟩ : S) = b0)
    (w1 w2 : List Letter)
    (hB1 : (q : Q) * a * (q : Q)⁻¹ = evalW a b 1 w1)
    (hB2 : (q : Q) * b * (q : Q)⁻¹ = evalW a b 1 w2)
    (hR1 : (u1 : S) * a0 * (u1 : S)⁻¹ = evalW a0 b0 1 w1)
    (hR2 : (u1 : S) * b0 * (u1 : S)⁻¹ = evalW a0 b0 1 w2) :
    Φ' q = u1 := by
  have e1 := pin_action t E Pg ψ Rg Φ' hcompat a b ha hb a0 b0 hψa hψb q ⟨a, ha⟩ a0 hψa w1 hB1
  have e2 := pin_action t E Pg ψ Rg Φ' hcompat a b ha hb a0 b0 hψa hψb q ⟨b, hb⟩ b0 hψb w2 hB2
  set d : S := (u1 : S)⁻¹ * (Φ' q : S) with hd
  have hda : d * a0 = a0 * d := by
    rw [hd]
    have : (Φ' q : S) * a0 = (u1 : S) * a0 * (u1 : S)⁻¹ * (Φ' q : S) := by
      rw [hR1, ← e1]; group
    calc (u1 : S)⁻¹ * (Φ' q : S) * a0 = (u1 : S)⁻¹ * ((Φ' q : S) * a0) := by group
      _ = (u1 : S)⁻¹ * ((u1 : S) * a0 * (u1 : S)⁻¹ * (Φ' q : S)) := by rw [this]
      _ = a0 * ((u1 : S)⁻¹ * (Φ' q : S)) := by group
  have hdb : d * b0 = b0 * d := by
    rw [hd]
    have : (Φ' q : S) * b0 = (u1 : S) * b0 * (u1 : S)⁻¹ * (Φ' q : S) := by
      rw [hR2, ← e2]; group
    calc (u1 : S)⁻¹ * (Φ' q : S) * b0 = (u1 : S)⁻¹ * ((Φ' q : S) * b0) := by group
      _ = (u1 : S)⁻¹ * ((u1 : S) * b0 * (u1 : S)⁻¹ * (Φ' q : S)) := by rw [this]
      _ = b0 * ((u1 : S)⁻¹ * (Φ' q : S)) := by group
  -- `d` centralises `Pg`
  have hP : ∀ x : Q, x ∈ closure ({a, b} : Set Q) →
      ∃ hxE : x ∈ E, Commute d (ψ ⟨x, hxE⟩ : S) := by
    intro x hx
    refine closure_induction (p := fun x _ => ∃ hxE : x ∈ E, Commute d (ψ ⟨x, hxE⟩ : S)) ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with rfl | hy
      · exact ⟨ha, by rw [hψa]; exact hda⟩
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨hb, by rw [hψb]; exact hdb⟩
    · exact ⟨E.one_mem, by
        have : (⟨1, E.one_mem⟩ : E) = 1 := rfl
        rw [this, map_one]; exact Commute.one_right d⟩
    · rintro y z _ _ ⟨hy, cy⟩ ⟨hz, cz⟩
      refine ⟨E.mul_mem hy hz, ?_⟩
      have : (⟨y * z, E.mul_mem hy hz⟩ : E) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [this, map_mul]; exact cy.mul_right cz
    · rintro y _ ⟨hy, cy⟩
      refine ⟨E.inv_mem hy, ?_⟩
      have : (⟨y⁻¹, E.inv_mem hy⟩ : E) = (⟨y, hy⟩ : E)⁻¹ := rfl
      rw [this, map_inv]; exact cy.inv_right
  have hdc : d ∈ centralizer (Pg : Set S) := by
    rw [mem_centralizer_iff]
    intro p hp
    obtain ⟨x, hx⟩ := ψ.surjective ⟨p, hp⟩
    have hpx : p = (ψ x : S) := by rw [hx]
    obtain ⟨hxE, hc⟩ := hP (x : Q) (hgen ▸ x.2)
    rw [hpx]
    have : (⟨(x : Q), hxE⟩ : E) = x := rfl
    rw [this] at hc
    exact hc.eq.symm
  rw [hcent, Subgroup.mem_bot] at hdc
  exact Subtype.ext (inv_mul_eq_one.mp hdc).symm

end CFSG.LeanEval.Ore.P5A
