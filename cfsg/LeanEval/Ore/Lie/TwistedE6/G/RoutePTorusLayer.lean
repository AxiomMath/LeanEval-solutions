module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePTorus
public import LeanEval.Ore.Lie.TrialityD4.RoutePTwDatum
public import CFSG.LieType.Steinberg.TwistedE6.Clause0

/-!
# ²E₆ route P (iv): the layer lemma for the level torus `z`

`w β = β (F4 node 1)`.  `z` acts on `X_β` by `μ^{w β}`; hence for `w β ≠ 0` the commutator map
`y ↦ [z, y]` is an injective (no fixed points, `root_fixed_trivial`) homomorphism of the finite abelian
group `X_β`, hence surjective (`levelTorus_surj`).  With `Datum.datum_layer`:
`z_layer_fpf`: `y ∈ RFil l`, `[z, y] ∈ RFil (l+1)` ⇒ `y ∈ RFil (l+1)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6G

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LeanEval.Ore.TrialityD4Core
open scoped commutatorElement

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- the F4 node-1 level -/
@[expose] def levelW (k : Type) [Field k] (θ : k →+* k) :
    (Fin (twistedDatum k θ).rank → ℤ) →+ ℤ :=
  Pi.evalAddMonoidHom (fun _ : Fin (twistedDatum k θ).rank => ℤ) (nf 1)

theorem levelW_apply (β : Fin (twistedDatum k θ).rank → ℤ) : levelW k θ β = β (nf 1) := rfl

/-- signed level `s • levelW` -/
@[expose] def levelWs (k : Type) [Field k] (θ : k →+* k) (s : ℤ) :
    (Fin (twistedDatum k θ).rank → ℤ) →+ ℤ := s • levelW k θ

theorem proj_nf1 (γ : Fin (Tag.rank .E6) → ℤ) : proj γ (nf 1) = γ (nd 3) := by
  change orbitSum orbitMap γ (nf 1) = γ (nd 3)
  unfold orbitSum
  have : Finset.univ.filter (fun j : Fin (Tag.rank .E6) => orbitMap j = nf 1) = {nd 3} := by
    decide +kernel
  rw [this, Finset.sum_singleton]

theorem level_fibre {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β) {γ : Fin (Tag.rank .E6) → ℤ}
    (hγ : γ ∈ fibreList β) : γ (nd 3) = β (nf 1) := by
  obtain ⟨-, hp⟩ := mem_fibreList hβ hγ
  have := proj_nf1 γ
  rw [hp] at this
  exact this.symm

theorem level_abs_le {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β) : |β (nf 1)| ≤ 3 := by
  obtain ⟨hr, hp⟩ := liftRoot_spec hβ
  have := proj_nf1 (liftRoot β)
  rw [hp] at this
  rw [this]
  exact (coweight_level _ (mem_rootFinset.2 hr)).2

theorem mu_zpow_ne_one {μ : kˣ} (hμ : ∀ l : ℕ, 1 ≤ l → l ≤ 3 → μ ^ l ≠ 1) {n : ℤ} (hn : n ≠ 0)
    (h3 : |n| ≤ 3) : μ ^ n ≠ 1 := by
  intro h
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have h' : μ ^ (-n) = 1 := by rw [zpow_neg, h, inv_one]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -n := ⟨(-n).toNat, Int.toNat_of_nonneg (by omega)⟩
    rw [← hm, zpow_natCast] at h'
    exact hμ m (by omega) (by rw [abs_le] at h3; omega) h'
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg (by omega)⟩
    rw [← hm, zpow_natCast] at h
    exact hμ m (by omega) (by rw [abs_le] at h3; omega) h

section Surj

variable (hθ : ∀ c, θ (θ c) = c) {μ : kˣ} (hμ : Units.map (θ : k →* k) μ = μ)
  (hμo : ∀ l : ℕ, 1 ≤ l → l ≤ 3 → μ ^ l ≠ 1)

include hμo in
/-- surjectivity of `y ↦ [z, y]` on `X_β` when `μ^{w β} ≠ 1`. -/
theorem levelTorus_surj {z : fixedGroup k θ} (hz : (z : e6Data_valid.minGroup k) = HL (levList μ))
    (hn : ∀ β, IsRoot .F4 β → ∀ x ∈ twistedRootGroup k θ β, z * x * z⁻¹ ∈ twistedRootGroup k θ β)
    {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β) (hlev : β (nf 1) ≠ 0)
    {x : fixedGroup k θ} (hx : x ∈ twistedRootGroup k θ β) :
    ∃ y ∈ twistedRootGroup k θ β, z * y * z⁻¹ * y⁻¹ = x := by
  classical
  haveI : Finite (Module.End k (Fin e6Data.d →₀ k)) := Module.finite_of_finite k
  haveI : Finite (fixedGroup k θ) := Subtype.finite
  set X := twistedRootGroup k θ β with hX
  have hcommX : ∀ a ∈ X, ∀ b ∈ X, a * b = b * a := by
    obtain ⟨α, hα, hp⟩ := exists_proj_eq hβ
    intro a ha b hb
    exact (commute_of_mem_sup_rootGroup_rho hα ((mem_twistedRootGroup_iff θ hα hp a).1 ha)
      ((mem_twistedRootGroup_iff θ hα hp b).1 hb)).eq |> fun h => Subtype.ext (by simpa using h)
  let f : X → X := fun y => ⟨z * y * z⁻¹ * (y : fixedGroup k θ)⁻¹,
    X.mul_mem (hn β hβ y y.2) (X.inv_mem y.2)⟩
  have hf : ∀ a b : X, f (a * b) = f a * f b := by
    intro a b
    apply Subtype.ext
    have hB : (z * (b : fixedGroup k θ) * z⁻¹ * (b : fixedGroup k θ)⁻¹) ∈ X :=
      X.mul_mem (hn β hβ b b.2) (X.inv_mem b.2)
    have hc := hcommX _ hB _ (X.inv_mem a.2)
    change z * ((a : fixedGroup k θ) * b) * z⁻¹ * ((a : fixedGroup k θ) * b)⁻¹ =
      (z * a * z⁻¹ * (a : fixedGroup k θ)⁻¹) * (z * b * z⁻¹ * (b : fixedGroup k θ)⁻¹)
    calc z * ((a : fixedGroup k θ) * b) * z⁻¹ * ((a : fixedGroup k θ) * b)⁻¹
        = (z * a * z⁻¹) * ((z * b * z⁻¹ * (b : fixedGroup k θ)⁻¹) * (a : fixedGroup k θ)⁻¹) := by group
      _ = (z * a * z⁻¹) * ((a : fixedGroup k θ)⁻¹ * (z * b * z⁻¹ * (b : fixedGroup k θ)⁻¹)) := by
          rw [hc]
      _ = _ := by group
  let F : X →* X := MonoidHom.mk' f hf
  have hchar : ∀ α ∈ fibreList β, HLchar (levList μ) α ≠ 1 := by
    intro α hα
    rw [HLchar_levList μ (mem_fibreList hβ hα).1, level_fibre hβ hα]
    exact mu_zpow_ne_one hμo hlev (level_abs_le hβ)
  have hη : ∃ η : ℤ, 0 < η * ht β := by
    have h0 : ht β ≠ 0 := by
      have key : ∀ β ∈ rootFinset Tag.F4, ht β ≠ 0 := by decide +kernel
      exact key β (mem_rootFinset.2 hβ)
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨-1, by linarith⟩
    · exact ⟨1, by linarith⟩
  obtain ⟨η, hη⟩ := hη
  have hinj : Function.Injective F := by
    refine (injective_iff_map_eq_one F).2 fun y hy => ?_
    have h1 : z * (y : fixedGroup k θ) * z⁻¹ * (y : fixedGroup k θ)⁻¹ = 1 :=
      congrArg Subtype.val hy
    have h2 : z * (y : fixedGroup k θ) = (y : fixedGroup k θ) * z := by
      exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h1)
    exact Subtype.ext (root_fixed_trivial z hz hβ hchar hη y.2 h2)
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.1 hinj ⟨x, hx⟩
  exact ⟨y, y.2, congrArg Subtype.val hy⟩

end Surj

end CFSG.LeanEval.Ore.TwistedE6G
