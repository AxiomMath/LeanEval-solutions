module

public import LeanEval.Ore.Sporadic.B.P5A.HS2Transfer
public import LeanEval.Ore.Sporadic.B.P5A.HoddGen

/-!
# `HS2Cover` from a cover of `R \ P` (piece A′, abstract instantiation)

`Q` finite, `t ∈ Q` of order 5, `E ≤ C_Q(t)`, `S` a finite group with `P ≤ R ≤ S`,
`P` normal of index 2 in `R` with trivial centraliser in `S`, `ψ : E ≃* P`, and
`Φ' : C_Q(t) →* R` surjective with kernel `⟨t⟩` that induces conjugation on `E` through `ψ`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.P5A

open Subgroup

variable {Q S : Type*} [Group Q] [Group S]

/-- `Φ'` agrees with `ψ` on `E`. -/
theorem phi_eq_psi (t : Q) (E : Subgroup Q) (hEt : E ≤ centralizer ({t} : Set Q))
    (Rg Pg : Subgroup S) (hPR : Pg ≤ Rg) (hcent : centralizer (Pg : Set S) = ⊥)
    (ψ : E ≃* Pg) (Φ' : centralizer ({t} : Set Q) →* Rg)
    (hcompat : ∀ (c : centralizer ({t} : Set Q)) (x y : E), (y : Q) = c * x * (c : Q)⁻¹ →
      (ψ y : S) = (Φ' c : S) * (ψ x : S) * (Φ' c : S)⁻¹)
    (e : E) : (Φ' ⟨e, hEt e.2⟩ : S) = (ψ e : S) := by
  set c : centralizer ({t} : Set Q) := ⟨e, hEt e.2⟩ with hc
  have hd : (ψ e : S)⁻¹ * (Φ' c : S) ∈ centralizer (Pg : Set S) := by
    rw [mem_centralizer_iff]
    intro p hp
    obtain ⟨x, hx⟩ := ψ.surjective ⟨p, hp⟩
    have hpx : p = (ψ x : S) := by rw [hx]
    have h1 := hcompat c x ⟨(e : Q) * x * (e : Q)⁻¹, by
      exact E.mul_mem (E.mul_mem e.2 x.2) (E.inv_mem e.2)⟩ rfl
    have h2 : (ψ ⟨(e : Q) * x * (e : Q)⁻¹, E.mul_mem (E.mul_mem e.2 x.2) (E.inv_mem e.2)⟩ : S) =
        (ψ e : S) * (ψ x : S) * (ψ e : S)⁻¹ := by
      have : (⟨(e : Q) * x * (e : Q)⁻¹, E.mul_mem (E.mul_mem e.2 x.2) (E.inv_mem e.2)⟩ : E) =
          e * x * e⁻¹ := rfl
      rw [this]; simp
    rw [h2] at h1
    rw [hpx]
    calc (ψ x : S) * ((ψ e : S)⁻¹ * (Φ' c : S))
        = (ψ e : S)⁻¹ * ((ψ e : S) * (ψ x : S) * (ψ e : S)⁻¹) * (Φ' c : S) := by group
      _ = (ψ e : S)⁻¹ * ((Φ' c : S) * (ψ x : S) * (Φ' c : S)⁻¹) * (Φ' c : S) := by rw [h1]
      _ = _ := by group
  rw [hcent, Subgroup.mem_bot] at hd
  exact (inv_mul_eq_one.mp hd).symm

end CFSG.LeanEval.Ore.P5A
