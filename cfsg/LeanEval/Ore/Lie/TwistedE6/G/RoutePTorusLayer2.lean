module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePTorusLayer

/-!
# ²E₆ route P (iv): `z_layer_fpf`

For the level torus `z`: `y ∈ RFil l`, `[z, y] ∈ RFil (l+1)` ⇒ `y ∈ RFil (l+1)`, for the filtration by the
F4 node-1 level `w` (`s = 1`) and by `-w` (`s = -1`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6G

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LeanEval.Ore.TrialityD4Core
open scoped commutatorElement

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem levelWs_apply (s : ℤ) (β : Fin (twistedDatum k θ).rank → ℤ) :
    levelWs k θ s β = s * β (nf 1) := rfl

theorem twistedRootGroup_comm {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β)
    {a b : fixedGroup k θ} (ha : a ∈ twistedRootGroup k θ β) (hb : b ∈ twistedRootGroup k θ β) :
    a * b = b * a := by
  obtain ⟨α, hα, hp⟩ := exists_proj_eq hβ
  exact Subtype.ext (by simpa using (commute_of_mem_sup_rootGroup_rho hα
    ((mem_twistedRootGroup_iff θ hα hp a).1 ha) ((mem_twistedRootGroup_iff θ hα hp b).1 hb)).eq)

variable {μ : kˣ} (hμo : ∀ l : ℕ, 1 ≤ l → l ≤ 3 → μ ^ l ≠ 1)

include hμo in
/-- **hsurj** in the exact form: every `x ∈ X_β` is `[z, y]` with `y ∈ X_β`. -/
theorem z_hsurj {z : fixedGroup k θ} (hz : (z : e6Data_valid.minGroup k) = HL (levList μ))
    (hn : ∀ β, IsRoot .F4 β → ∀ x ∈ twistedRootGroup k θ β, z * x * z⁻¹ ∈ twistedRootGroup k θ β)
    (s : ℤ) (l : ℤ) (hl : 1 ≤ l)
    (α : Fin (twistedDatum k θ).rank → ℤ) (hα : α ∈ (twistedDatum k θ).roots)
    (hw : levelWs k θ s α = l) {x : fixedGroup k θ} (hx : x ∈ (twistedDatum k θ).rootGroup α) :
    ∃ y ∈ (twistedDatum k θ).rootGroup α, (z * y * z⁻¹ * y⁻¹)⁻¹ * x = 1 := by
  have hroot := isRoot_of_mem_twistedDatum_roots θ hα
  have hlev : α (nf 1) ≠ 0 := by
    intro h0
    rw [levelWs_apply, h0, mul_zero] at hw
    omega
  obtain ⟨y, hy, hyx⟩ := levelTorus_surj hμo hz hn hroot hlev hx
  exact ⟨y, hy, by rw [hyx, inv_mul_cancel]⟩

include hμo in
/-- **`z_layer_fpf`** -/
theorem z_layer_fpf {z : fixedGroup k θ} (hz : (z : e6Data_valid.minGroup k) = HL (levList μ))
    (hn : ∀ β, IsRoot .F4 β → ∀ x ∈ twistedRootGroup k θ β, z * x * z⁻¹ ∈ twistedRootGroup k θ β)
    (s : ℤ) (l : ℤ) (hl : 1 ≤ l) :
    ∀ y ∈ Datum.RFil (twistedDatum k θ) (levelWs k θ s) l,
      z * y * z⁻¹ * y⁻¹ ∈ Datum.RFil (twistedDatum k θ) (levelWs k θ s) (l + 1) →
      y ∈ Datum.RFil (twistedDatum k θ) (levelWs k θ s) (l + 1) := by
  haveI : Finite (Module.End k (Fin e6Data.d →₀ k)) := Module.finite_of_finite k
  haveI : Finite (fixedGroup k θ) := Subtype.finite
  have habel : ∀ β ∈ (twistedDatum k θ).roots, ∀ x ∈ (twistedDatum k θ).rootGroup β,
      ∀ y ∈ (twistedDatum k θ).rootGroup β, x * y = y * x := fun β hβ x hx y hy =>
    twistedRootGroup_comm (isRoot_of_mem_twistedDatum_roots θ hβ) hx hy
  have hpar := Datum.hpar_of_reduced (twistedDatum k θ) (levelWs k θ s) rfl habel
  have hcomm := Datum.datum_comm (twistedDatum k θ) (levelWs k θ s)
    (commutator_mem_twistedDatum (k := k) (θ := θ)) hpar
  refine Datum.datum_layer (twistedDatum k θ) (levelWs k θ s) hcomm l hl z
    (fun α hα _ x hx => hn α (isRoot_of_mem_twistedDatum_roots θ hα) x hx)
    (fun α hα hw x hx => ?_)
  obtain ⟨y, hy, h1⟩ := z_hsurj hμo hz hn s l hl α hα hw hx
  exact ⟨y, hy, by rw [h1]; exact one_mem _⟩

end CFSG.LeanEval.Ore.TwistedE6G
