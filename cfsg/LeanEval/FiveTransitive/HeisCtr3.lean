module

public import LeanEval.FiveTransitive.HeisCtr

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

namespace HeisCtr

variable {K : Type} [Group K]

theorem cj_eq_of_conj_le [Finite K] {g : K} {W : Subgroup K} (h : ∀ w ∈ W, g * w * g⁻¹ ∈ W) :
    cj g W = W := by
  have hle : cj g W ≤ W := by
    intro x hx
    have := h _ hx
    have e : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rwa [e] at this
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [card_cj])

theorem cj_eq_map (g : K) (W : Subgroup K) : cj g W = W.map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [mem_cj, Subgroup.mem_map]
  constructor
  · intro h
    exact ⟨g⁻¹ * x * g, h, by simp [MulAut.conj_apply]; group⟩
  · rintro ⟨w, hw, rfl⟩
    have e : g⁻¹ * (g * w * g⁻¹) * g = w := by group
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [e]; exact hw

theorem mem_cj_iff_inv {g : K} {W : Subgroup K} (h : cj g W = W) {x : K} (hx : x ∈ W) :
    g⁻¹ * x * g ∈ W := by
  rw [← h] at hx
  exact hx

end HeisCtr

end CFSG.Applications.LeanEval.FiveTransitive
