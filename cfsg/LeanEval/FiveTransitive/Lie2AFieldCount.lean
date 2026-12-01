module

public import CFSG.ClassicalGroups.Unitary.Form

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.ClassicalGroups.Unitary

variable {K : Type*} [Field K] [Finite K] {σ : K ≃+* K}

/-- The trace `c ↦ c + σ c` as an additive map. -/
@[expose] noncomputable def trAdd (σ : K ≃+* K) : K →+ K :=
  AddMonoidHom.id K + (σ : K →+* K).toAddMonoidHom

theorem trAdd_apply (c : K) : trAdd σ c = c + σ c := rfl

theorem mem_range_trAdd (hσ : IsUnitaryInvolution σ) {t : K} :
    t ∈ (trAdd σ).range ↔ σ t = t := by
  constructor
  · rintro ⟨c, rfl⟩
    exact hσ.trace_fixed c
  · intro h
    obtain ⟨c, hc⟩ := hσ.trace_surj t h
    exact ⟨c, hc⟩

/-- The size of the fixed field. -/
@[expose] noncomputable def fixCard (σ : K ≃+* K) : ℕ := Nat.card (trAdd σ).range

theorem card_ker_trAdd (hσ : IsUnitaryInvolution σ) :
    Nat.card (trAdd σ).ker = fixCard σ := by
  obtain ⟨τ, hτ0, hτ⟩ := hσ.exists_traceZero
  have hστ : σ τ = -τ := by linear_combination hτ
  have hστ' : σ τ⁻¹ = -τ⁻¹ := by rw [map_inv₀, hστ, inv_neg]
  have hker : ∀ c : K, c ∈ (trAdd σ).ker ↔ σ c = -c := by
    intro c
    rw [AddMonoidHom.mem_ker, trAdd_apply]
    constructor <;> intro h <;> linear_combination h
  have hmem : ∀ c : (trAdd σ).ker, (c : K) * τ⁻¹ ∈ (trAdd σ).range := by
    intro c
    rw [mem_range_trAdd hσ, map_mul, hστ', (hker c).mp c.2]
    ring
  refine Nat.card_congr (Equiv.ofBijective (fun c => (⟨(c : K) * τ⁻¹, hmem c⟩ : (trAdd σ).range))
    ⟨?_, ?_⟩)
  · intro c c' h
    have := congrArg Subtype.val h
    simp only [mul_left_inj' (inv_ne_zero hτ0)] at this
    exact Subtype.ext this
  · rintro ⟨t, ht⟩
    have hσt := (mem_range_trAdd hσ).mp ht
    refine ⟨⟨t * τ, (hker _).mpr ?_⟩, ?_⟩
    · rw [map_mul, hσt, hστ]; ring
    · apply Subtype.ext
      simp [hτ0]

theorem card_eq_fixCard_sq (hσ : IsUnitaryInvolution σ) : Nat.card K = fixCard σ * fixCard σ := by
  have h := (trAdd σ).ker.card_mul_index
  rw [AddSubgroup.index_ker, card_ker_trAdd hσ] at h
  exact h.symm.trans (by rfl)

/-- Every fibre of the trace over a fixed element has `fixCard σ` points. -/
theorem card_trace_fiber (hσ : IsUnitaryInvolution σ) {t : K} (ht : σ t = t) :
    Nat.card {c : K // c + σ c = t} = fixCard σ := by
  obtain ⟨c0, hc0⟩ := hσ.trace_surj t ht
  rw [← card_ker_trAdd hσ]
  refine Nat.card_congr (Equiv.ofBijective (fun c => (⟨(c : K) - c0, ?_⟩ : (trAdd σ).ker)) ⟨?_, ?_⟩)
  · rw [AddMonoidHom.mem_ker, trAdd_apply, map_sub]
    have := c.2
    linear_combination this - hc0
  · intro c c' h
    have := congrArg Subtype.val h
    exact Subtype.ext (sub_left_inj.mp this)
  · rintro ⟨d, hd⟩
    refine ⟨⟨d + c0, ?_⟩, ?_⟩
    · rw [AddMonoidHom.mem_ker, trAdd_apply] at hd
      rw [map_add]; linear_combination hd + hc0
    · apply Subtype.ext; simp

end CFSG.Applications.LeanEval.FiveTransitive
