module

public import LeanEval.FiveTransitive.HRc8
public import LeanEval.FiveTransitive.HeisCtr3
public import LeanEval.FiveTransitive.G2C3Conj

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

namespace HRc

variable {K F I : Type} [Group K] [Field F] [DecidableEq I] (D : HRc K F I)
  [Fintype I] [Fintype F] [Finite K]

theorem mem_A_iff_central {a : K} : a ∈ D.A ↔ a ∈ D.E ∧ ∀ e ∈ D.E, Commute a e := by
  constructor
  · intro ha
    exact ⟨D.A_le_E ha, fun e he => D.central_A ha he⟩
  · rintro ⟨haE, hc⟩
    rw [D.mem_A_iff haE]
    funext k
    apply D.Zc_inj
    rw [← D.f_spec haE k, Pi.zero_apply, D.Zc_zero]
    exact comm_eq_one_c (hc _ (D.X_mem_E k 1))

/-- A radical-normalising element normalises `E`, `A` and `Z`. -/
theorem cj_norm (g : K) (hx : ∀ i c, g * D.X i c * g⁻¹ ∈ D.E)
    (hz : ∀ c, g * D.Zc c * g⁻¹ ∈ D.Z) :
    HeisCtr.cj g D.E = D.E ∧ HeisCtr.cj g D.A = D.A ∧ HeisCtr.cj g D.Z = D.Z := by
  have hZ : ∀ w ∈ D.Z, g * w * g⁻¹ ∈ D.Z := by
    intro w hw
    obtain ⟨c, rfl⟩ := D.mem_Z_iff.1 hw
    exact hz c
  have hE : ∀ w ∈ D.E, g * w * g⁻¹ ∈ D.E := by
    intro w hw
    refine Subgroup.closure_induction (p := fun w _ => g * w * g⁻¹ ∈ D.E) ?_ ?_ ?_ ?_ hw
    · intro s hs
      rcases hs with ⟨d, rfl⟩ | hs
      · exact D.Z_le_E (hz (Multiplicative.toAdd d))
      · obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.1 hs |>.imp fun i h => h
        exact hx i (Multiplicative.toAdd a)
    · simpa using D.E.one_mem
    · intro a b _ _ ha hb
      have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [this]; exact D.E.mul_mem ha hb
    · intro a _ ha
      have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [this]; exact D.E.inv_mem ha
  have hcE := HeisCtr.cj_eq_of_conj_le hE
  refine ⟨hcE, ?_, HeisCtr.cj_eq_of_conj_le hZ⟩
  refine HeisCtr.cj_eq_of_conj_le (fun a ha => ?_)
  rw [D.mem_A_iff_central] at ha ⊢
  refine ⟨hE a ha.1, fun e he => ?_⟩
  have h1 := HeisCtr.mem_cj_iff_inv hcE he
  have h2 := (ha.2 _ h1).eq
  show g * a * g⁻¹ * e = e * (g * a * g⁻¹)
  calc g * a * g⁻¹ * e = g * (a * (g⁻¹ * e * g)) * g⁻¹ := by group
    _ = g * ((g⁻¹ * e * g) * a) * g⁻¹ := by rw [h2]
    _ = e * (g * a * g⁻¹) := by group

theorem hconj_of_scaling (Dg : Subgroup K)
    (hlam : ∀ lam : Fˣ, ∃ k ∈ Dg, ∀ c, k * D.Zc c * k⁻¹ = D.Zc ((lam : F) * c)) :
    ∀ Z0 : Subgroup K, Z0 ≤ D.Z → Z0 ≠ D.Z →
      Nat.card Z0 ≤ Nat.card (Set.range fun d : Dg => HeisCtr.cj d.1 Z0) := by
  intro Z0 h0 hne
  have := card_le_card_conj_of_scalingD Dg D.z D.hz hlam Z0 h0 hne
  have e : (fun d : Dg => Z0.map (MulAut.conj d.1).toMonoidHom) = fun d : Dg => HeisCtr.cj d.1 Z0 :=
    funext fun d => (HeisCtr.cj_eq_map d.1 Z0).symm
  rw [e] at this
  exact this

/-- Elements normalising `E`, `A` and `Z`. -/
@[expose] def Dgrp : Subgroup K where
  carrier := {g | HeisCtr.cj g D.E = D.E ∧ HeisCtr.cj g D.A = D.A ∧ HeisCtr.cj g D.Z = D.Z}
  one_mem' := ⟨HeisCtr.cj_one _, HeisCtr.cj_one _, HeisCtr.cj_one _⟩
  mul_mem' := fun {a b} ha hb => ⟨by rw [HeisCtr.cj_mul, hb.1, ha.1],
    by rw [HeisCtr.cj_mul, hb.2.1, ha.2.1], by rw [HeisCtr.cj_mul, hb.2.2, ha.2.2]⟩
  inv_mem' := fun {a} ha => by
    have key : ∀ W : Subgroup K, HeisCtr.cj a W = W → HeisCtr.cj a⁻¹ W = W := by
      intro W h
      have := HeisCtr.cj_mul a⁻¹ a W
      rw [inv_mul_cancel, HeisCtr.cj_one, h] at this
      exact this.symm
    exact ⟨key _ ha.1, key _ ha.2.1, key _ ha.2.2⟩

theorem mem_Dgrp_of (g : K) (hx : ∀ i c, g * D.X i c * g⁻¹ ∈ D.E)
    (hz : ∀ c, g * D.Zc c * g⁻¹ ∈ D.Z) : g ∈ D.Dgrp := D.cj_norm g hx hz

end HRc

end CFSG.Applications.LeanEval.FiveTransitive
