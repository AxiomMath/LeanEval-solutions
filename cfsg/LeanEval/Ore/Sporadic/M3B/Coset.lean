module

public import LeanEval.Ore.Sporadic.Fusion.Count

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B

variable {G : Type*} [Group G]

/-- `x` has a unique fixed point on `G ⧸ H` (namely the coset of `1`). -/
def FixUnique (H : Subgroup G) (x : G) : Prop := ∀ a : G, a⁻¹ * x * a ∈ H → a ∈ H

/-- The subgroup `Y` has a unique fixed point on `G ⧸ H`. -/
def FixUniqueSub (H Y : Subgroup G) : Prop :=
  ∀ a : G, (∀ y ∈ Y, a⁻¹ * y * a ∈ H) → a ∈ H

theorem fixUnique_iff_quotient (H : Subgroup G) (x : G) :
    FixUnique H x ↔ ∀ q : G ⧸ H, x • q = q → q = ((1 : G) : G ⧸ H) := by
  constructor
  · intro h q hq
    induction q using QuotientGroup.induction_on with
    | H a =>
      rw [smul_quotient_mk_eq_iff] at hq
      exact (QuotientGroup.eq.mpr (by simpa using h a hq))
  · intro h a ha
    have := h a ((smul_quotient_mk_eq_iff x a H).mpr ha)
    simpa using QuotientGroup.eq.mp this

theorem fixUniqueSub_iff_quotient (H Y : Subgroup G) :
    FixUniqueSub H Y ↔
      ∀ q : G ⧸ H, (∀ y ∈ Y, y • q = q) → q = ((1 : G) : G ⧸ H) := by
  constructor
  · intro h q hq
    induction q using QuotientGroup.induction_on with
    | H a =>
      exact QuotientGroup.eq.mpr (by
        simpa using h a fun y hy => (smul_quotient_mk_eq_iff y a H).mp (hq y hy))
  · intro h a ha
    have := h a fun y hy => (smul_quotient_mk_eq_iff y a H).mpr (ha y hy)
    simpa using QuotientGroup.eq.mp this

/-- Fixed points of `x` are controlled by `C_G(x) ≤ H` and `H`-fusion of `x`-conjugates in `H`. -/
theorem fixUnique_of_centralizer {H : Subgroup G} {x : G}
    (hC : Subgroup.centralizer {x} ≤ H)
    (hf : ∀ a : G, a⁻¹ * x * a ∈ H → ∃ h ∈ H, a⁻¹ * x * a = h⁻¹ * x * h) :
    FixUnique H x := by
  intro a ha
  obtain ⟨h, hh, e⟩ := hf a ha
  have hc : a * h⁻¹ ∈ Subgroup.centralizer {x} := by
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    have : h * (a⁻¹ * x * a) * h⁻¹ = x := by rw [e]; group
    calc x * (a * h⁻¹) = a * h⁻¹ * (h * (a⁻¹ * x * a) * h⁻¹) := by group
      _ = a * h⁻¹ * x := by rw [this]
  have := hC hc
  simpa using H.mul_mem this hh

/-- Subgroup analogue: `N_G(Y) ≤ H` and `H`-fusion of the `G`-conjugates of `Y` lying in `H`. -/
theorem fixUniqueSub_of_normalizer {H Y : Subgroup G}
    (hN : Subgroup.normalizer (Y : Set G) ≤ H)
    (hf : ∀ a : G, (∀ y ∈ Y, a⁻¹ * y * a ∈ H) →
      ∃ h ∈ H, ∀ y : G, y ∈ Y ↔ h * (a⁻¹ * y * a) * h⁻¹ ∈ Y) :
    FixUniqueSub H Y := by
  intro a ha
  obtain ⟨h, hh, e⟩ := hf a ha
  have hn : (a * h⁻¹)⁻¹ ∈ Subgroup.normalizer (Y : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro y
    have h1 : (a * h⁻¹)⁻¹ * y * ((a * h⁻¹)⁻¹)⁻¹ = h * (a⁻¹ * y * a) * h⁻¹ := by group
    rw [h1]
    exact e y
  have := hN ((Subgroup.normalizer (Y : Set G)).inv_mem hn)
  simpa using H.mul_mem this hh

theorem fixUnique_pow {H : Subgroup G} {x : G} {m : ℕ} (h : FixUnique H (x ^ m)) :
    FixUnique H x := by
  intro a ha
  apply h
  have : a⁻¹ * x ^ m * a = (a⁻¹ * x * a) ^ m := by
    simpa using map_pow (MulAut.conj a⁻¹) x m
  rw [this]; exact H.pow_mem ha m

theorem fixUnique_conj {H : Subgroup G} {x h : G} (hx : FixUnique H x) (hh : h ∈ H) :
    FixUnique H (h⁻¹ * x * h) := by
  intro a ha
  have : (h * a)⁻¹ * x * (h * a) ∈ H := by simpa [mul_assoc] using ha
  have := hx _ this
  simpa using H.mul_mem (H.inv_mem hh) this

theorem fixUnique_conj' {H : Subgroup G} {x h : G} (hx : FixUnique H x) (hh : h ∈ H) :
    FixUnique H (h * x * h⁻¹) := by
  simpa using fixUnique_conj hx (H.inv_mem hh)

end CFSG.LeanEval.Ore.M3B
