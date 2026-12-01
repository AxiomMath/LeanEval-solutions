module

public import LeanEval.Ore.Lie.F4.AdjointStruct

/-!
# `U`, `V`, `h` in `AdjointQuotient τ K` with trivial centraliser
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley

section Quot

variable {M : Type*} [Group M] (G : Subgroup M) (N : Subgroup M) (H : G)

/-- Image of a subgroup of `M` in `G ⧸ center G`. -/
@[expose] def imgQ : Subgroup (G ⧸ Subgroup.center G) :=
  (N.subgroupOf G).map (QuotientGroup.mk' (Subgroup.center G))

theorem imgQ_norm (hN : ∀ g ∈ N, (H : M) * g * (H : M)⁻¹ ∈ N) {x : G ⧸ Subgroup.center G}
    (hx : x ∈ imgQ G N) : (QuotientGroup.mk H) * x * (QuotientGroup.mk H)⁻¹ ∈ imgQ G N := by
  obtain ⟨g, hg, rfl⟩ := hx
  refine ⟨H * g * H⁻¹, ?_, by simp⟩
  exact hN _ hg

theorem imgQ_cent (hN : ∀ g ∈ N, (H : M) * g * (H : M)⁻¹ ∈ N)
    (hc : ∀ g ∈ N, (H : M) * g = g * (H : M) → g = 1) {x : G ⧸ Subgroup.center G}
    (hx : x ∈ imgQ G N) (hcomm : (QuotientGroup.mk H) * x = x * (QuotientGroup.mk H)) :
    x = 1 := by
  obtain ⟨g, hg, rfl⟩ := hx
  have hg' : (g : M) ∈ N := hg
  have h1 : (QuotientGroup.mk (H * g) : G ⧸ Subgroup.center G) = QuotientGroup.mk (g * H) := by
    simpa using hcomm
  rw [QuotientGroup.eq] at h1
  have hwc : (g * H)⁻¹ * (H * g) ∈ Subgroup.center G := by
    have := Subgroup.inv_mem _ h1
    simpa [mul_assoc] using this
  set w : G := (g * H)⁻¹ * (H * g) with hw
  have hHg : H * g = g * H * w := by rw [hw]; group
  have hcw : ∀ y : G, y * w = w * y := fun y => Subgroup.mem_center_iff.1 hwc y
  have hwM : (H : M) * g * (H : M)⁻¹ = g * w := by
    have e1 : ((H : M) * g) = (g : M) * H * w := congrArg Subtype.val hHg
    have e2 : (H : M) * (w : M) = (w : M) * H := congrArg Subtype.val (hcw H)
    calc (H : M) * g * (H : M)⁻¹ = (g : M) * H * w * (H : M)⁻¹ := by rw [e1]
      _ = (g : M) * (H * w) * (H : M)⁻¹ := by group
      _ = (g : M) * (w * H) * (H : M)⁻¹ := by rw [e2]
      _ = g * w := by group
  have hwN : (w : M) ∈ N := by
    have := N.mul_mem (N.inv_mem hg') (hN g hg')
    rw [hwM] at this
    simpa using this
  have hwH : (H : M) * w = w * H := congrArg Subtype.val (hcw H)
  have hw1 : (w : M) = 1 := hc _ hwN hwH
  have hw1' : w = 1 := Subtype.ext hw1
  rw [hw1', mul_one] at hHg
  have hgM : (H : M) * g = g * H := congrArg Subtype.val hHg
  have : (g : M) = 1 := hc _ hg' hgM
  have hg1 : g = 1 := Subtype.ext this
  simp [hg1]

end Quot

end CFSG.LeanEval.Ore.Chev
