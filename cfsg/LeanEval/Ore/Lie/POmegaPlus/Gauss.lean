module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Group

/-!
# Ellers–Gordeev criterion for a quotient `H / Z` with normalising conjugators

`H ≤ Γ` is normalised by the subgroup `C`, `Z ≤ Γ` is central.  If every `g ∈ H \ Z` has a `Γ`-conjugate in
`U·V·Z` and `h ∈ H` is regular on `U` and `V`, then every element of `H ⧸ Z.subgroupOf H`
is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore

theorem commutatorSet_quot_of_gauss {Γ : Type*} [Group Γ] (H Z C : Subgroup Γ)
    [(Z.subgroupOf H).Normal]
    (hZ : ∀ z ∈ Z, ∀ c : Γ, c * z = z * c)
    (hN : ∀ c ∈ C, ∀ x ∈ H, c * x * c⁻¹ ∈ H)
    (U V : Set Γ) (hU : U ⊆ H) (hV : V ⊆ H) (h : Γ) (hh : h ∈ H)
    (gauss : ∀ g ∈ H, g ∉ Z → ∃ c ∈ C, ∃ u ∈ U, ∃ v ∈ V, ∃ z ∈ Z, c * g * c⁻¹ = u * v * z)
    (regU : ∀ u ∈ U, ∃ x ∈ H, u = x⁻¹ * h * x * h⁻¹)
    (regV : ∀ v ∈ V, ∃ y ∈ H, v = h * y * h⁻¹ * y⁻¹) :
    commutatorSet (H ⧸ Z.subgroupOf H) = Set.univ := by
  refine Set.eq_univ_of_forall fun q => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  by_cases hgZ : (g : Γ) ∈ Z
  · have : (QuotientGroup.mk g : H ⧸ Z.subgroupOf H) = 1 :=
      (QuotientGroup.eq_one_iff g).2 hgZ
    rw [this]; exact ⟨1, 1, by simp [commutatorElement_def]⟩
  obtain ⟨c, hcC, u, hu, v, hv, z, hz, hc⟩ := gauss g g.2 hgZ
  obtain ⟨x, hx, rfl⟩ := regU u hu
  obtain ⟨y, hy, rfl⟩ := regV v hv
  have hcinv : ∀ w ∈ H, c⁻¹ * w * c ∈ H := fun w hw => by
    simpa using hN c⁻¹ (C.inv_mem hcC) w hw
  -- g = c⁻¹ [h, x y] ' c * z with conjugation by x
  have key : (g : Γ) = (c⁻¹ * x⁻¹ * h * x * c) * (c⁻¹ * y * x * c) * (c⁻¹ * x⁻¹ * h * x * c)⁻¹
      * (c⁻¹ * y * x * c)⁻¹ * z := by
    have e : (g : Γ) = c⁻¹ * (x⁻¹ * h * x * h⁻¹ * (h * y * h⁻¹ * y⁻¹) * z) * c := by
      rw [← hc]; group
    rw [e]
    have : c⁻¹ * (x⁻¹ * h * x * h⁻¹ * (h * y * h⁻¹ * y⁻¹) * z) * c
        = c⁻¹ * (x⁻¹ * h * x * h⁻¹ * (h * y * h⁻¹ * y⁻¹)) * c * z := by
      have := hZ z hz c
      calc _ = c⁻¹ * (x⁻¹ * h * x * h⁻¹ * (h * y * h⁻¹ * y⁻¹)) * (z * c) := by group
        _ = _ := by rw [← this]; group
    rw [this]; group
  have ha : c⁻¹ * x⁻¹ * h * x * c ∈ H := by
    have := hcinv (x⁻¹ * h * x) (H.mul_mem (H.mul_mem (H.inv_mem hx) hh) hx)
    simpa [mul_assoc] using this
  have hb : c⁻¹ * y * x * c ∈ H := by
    have := hcinv (y * x) (H.mul_mem hy hx)
    simpa [mul_assoc] using this
  have hzH : z ∈ H := by
    have hA : x⁻¹ * h * x * h⁻¹ * (h * y * h⁻¹ * y⁻¹) ∈ H := by
      refine H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hx) hh) hx) (H.inv_mem hh))
        (H.mul_mem (H.mul_mem (H.mul_mem hh hy) (H.inv_mem hh)) (H.inv_mem hy))
    have hg : c * (g : Γ) * c⁻¹ ∈ H := hN c hcC g g.2
    have e : z = (x⁻¹ * h * x * h⁻¹ * (h * y * h⁻¹ * y⁻¹))⁻¹ * (c * g * c⁻¹) := by
      rw [hc]; group
    rw [e]; exact H.mul_mem (H.inv_mem hA) hg
  refine ⟨QuotientGroup.mk ⟨_, ha⟩, QuotientGroup.mk ⟨_, hb⟩, ?_⟩
  have hzq : (QuotientGroup.mk ⟨z, hzH⟩ : H ⧸ Z.subgroupOf H) = 1 :=
    (QuotientGroup.eq_one_iff _).2 hz
  have : (QuotientGroup.mk g : H ⧸ Z.subgroupOf H) =
      QuotientGroup.mk ⟨_, ha⟩ * QuotientGroup.mk ⟨_, hb⟩ * (QuotientGroup.mk ⟨_, ha⟩)⁻¹
        * (QuotientGroup.mk ⟨_, hb⟩)⁻¹ * QuotientGroup.mk ⟨z, hzH⟩ := by
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1
    exact Subtype.ext key
  rw [this, hzq, mul_one, commutatorElement_def]

end CFSG.LeanEval.Ore
