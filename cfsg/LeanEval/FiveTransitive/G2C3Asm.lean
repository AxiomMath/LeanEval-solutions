module

public import LeanEval.FiveTransitive.G2C3Irr2
public import LeanEval.FiveTransitive.G2C3Conj

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open HeisCtr

namespace HD

variable {K F : Type} [Group K] [Field F] {D : HD K F}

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

/-- Elements normalising `E`, `A` and `Z`. -/
@[expose] def Dgrp (D : HD K F) : Subgroup K where
  carrier := {g | cj g D.Ez = D.Ez ∧ cj g D.Az = D.Az ∧ cj g D.Zz = D.Zz}
  one_mem' := ⟨cj_one _, cj_one _, cj_one _⟩
  mul_mem' := fun {a b} ha hb => ⟨by rw [cj_mul, hb.1, ha.1], by rw [cj_mul, hb.2.1, ha.2.1],
    by rw [cj_mul, hb.2.2, ha.2.2]⟩
  inv_mem' := fun {a} ha => by
    have key : ∀ W : Subgroup K, cj a W = W → cj a⁻¹ W = W := by
      intro W h
      have := cj_mul a⁻¹ a W
      rw [inv_mul_cancel, cj_one, h] at this
      exact this.symm
    exact ⟨key _ ha.1, key _ ha.2.1, key _ ha.2.2⟩

variable [Fintype F] [Finite K]

theorem Good.mem_Dgrp (hinj : Function.Injective D.ι) {g : K} {μ ν φ ψ : F →+ F}
    (h : D.Good g μ ν φ ψ) : g ∈ Dgrp D := by
  refine ⟨cj_eq_of_conj_le fun w hw => h.conj_Ez hinj hw,
    cj_eq_of_conj_le fun w hw => h.conj_Az hinj hw, cj_eq_of_conj_le fun w hw => ?_⟩
  obtain ⟨c, rfl⟩ := hw
  obtain ⟨c', hc'⟩ := h.2.2.2.2 (Multiplicative.toAdd c)
  have : g * D.z c * g⁻¹ = D.Zc c' := hc'
  rw [this]; exact ⟨Multiplicative.ofAdd c', rfl⟩

variable (C : HC D)

theorem HC.range_le_Dgrp (hinj : Function.Injective D.ι) : C.Θ.range ≤ Dgrp D := by
  rw [MonoidHom.range_eq_map, ← SL2.closure_tU_tL, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨x, (⟨c, rfl⟩ | ⟨c, rfl⟩), rfl⟩
  · exact (C.hU c).mem_Dgrp hinj
  · exact (C.hL c).mem_Dgrp hinj

theorem HC.range_central : ∀ l ∈ C.Θ.range, ∀ z ∈ D.Zz, l * z * l⁻¹ = z := by
  have hle : C.Θ.range ≤ Subgroup.centralizer (D.Zz : Set K) := by
    rw [MonoidHom.range_eq_map, ← SL2.closure_tU_tL, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨x, (⟨c, rfl⟩ | ⟨c, rfl⟩), rfl⟩
    · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      rintro _ ⟨d, rfl⟩
      have := C.hUz c (Multiplicative.toAdd d)
      exact (mul_inv_eq_iff_eq_mul.1 this).symm
    · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      rintro _ ⟨d, rfl⟩
      have := C.hLz c (Multiplicative.toAdd d)
      exact (mul_inv_eq_iff_eq_mul.1 this).symm
  intro l hl z hz
  have := Subgroup.mem_centralizer_iff.1 (hle hl) z hz
  rw [← this]; group

theorem HC.tor_mem (C : HC D) (hinj : Function.Injective D.ι) (lam : Fˣ) :
    ∃ k ∈ Dgrp D, ∀ c : F, k * D.z (Multiplicative.ofAdd c) * k⁻¹ =
      D.z (Multiplicative.ofAdd ((lam : F) * c)) := by
  obtain ⟨k, hk, hkz⟩ := C.tor lam
  obtain ⟨m0, h0⟩ := hk 0
  obtain ⟨m1, h1⟩ := hk 1
  obtain ⟨m2, h2⟩ := hk 2
  obtain ⟨m3, h3⟩ := hk 3
  refine ⟨k, ?_, hkz⟩
  refine Good.mem_Dgrp hinj (μ := AddMonoidHom.mulLeft m0) (ν := AddMonoidHom.mulLeft m3)
    (φ := 0) (ψ := 0) ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨1, D.Az.one_mem, ?_⟩
    simp [h0, X_zero]
  · intro b
    refine ⟨1, D.Az.one_mem, ?_⟩
    simp [h3, X_zero]
  · intro a
    rw [h1]; exact X1_mem _
  · intro a
    rw [h2]; exact X2_mem _
  · intro c
    exact ⟨_, hkz c⟩

end HD

end CFSG.Applications.LeanEval.FiveTransitive
