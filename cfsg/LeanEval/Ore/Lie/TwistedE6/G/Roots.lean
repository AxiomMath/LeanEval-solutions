module

public import CFSG.LieType.Steinberg.TwistedE6.Roots

/-!
# ²E₆: root lists and fibres of `proj : E₆ roots → F₄ roots` (item R)

Everything here is finite root combinatorics, proved by `decide +kernel` over the root lists.
`F4` nodes: 0, 1 long (fixed E₆ nodes 1, 3), 2, 3 short (E₆ pairs `{2,4}`, `{0,5}`).
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6

instance : NeZero (Tag.rank .F4) := ⟨by decide⟩
instance : NeZero (Tag.rank .E6) := ⟨by decide⟩

abbrev F4V : Type := Fin (Tag.rank .F4) → ℤ
abbrev E6V : Type := Fin (Tag.rank .E6) → ℤ

/-- The 48 roots of F₄. -/
@[expose] def f4L : List F4V := (List.range (Tag.rootCertificate .F4).roots.length).map f4Root
/-- The 72 roots of E₆. -/
@[expose] def e6L : List E6V := (List.range (Tag.rootCertificate .E6).roots.length).map e6Root

theorem mem_f4L_iff {β : F4V} : β ∈ f4L ↔ IsRoot .F4 β := by
  rw [f4L, List.mem_map, RootCertificate.isRoot_iff (Tag.rootCertificate_check .F4)]
  simp only [List.mem_range]

theorem mem_e6L_iff {α : E6V} : α ∈ e6L ↔ IsRoot .E6 α := by
  rw [e6L, List.mem_map, RootCertificate.isRoot_iff (Tag.rootCertificate_check .E6)]
  simp only [List.mem_range]

theorem f4L_length : f4L.length = 48 := by decide +kernel
theorem e6L_length : e6L.length = 72 := by decide +kernel

/-- Quantifying over F₄ roots is a finite check. -/
theorem forall_f4 {P : F4V → Prop} : (∀ β, IsRoot .F4 β → P β) ↔ ∀ β ∈ f4L, P β :=
  ⟨fun h β hβ => h β (mem_f4L_iff.1 hβ), fun h β hβ => h β (mem_f4L_iff.2 hβ)⟩

theorem forall_e6 {P : E6V → Prop} : (∀ α, IsRoot .E6 α → P α) ↔ ∀ α ∈ e6L, P α :=
  ⟨fun h α hα => h α (mem_e6L_iff.1 hα), fun h α hα => h α (mem_e6L_iff.2 hα)⟩

/-! ### the involution `rho` -/

theorem rhoPerm_values : ∀ i : Fin (Tag.rank .E6), rhoPerm i = (![5, 1, 4, 3, 2, 0] : Fin (Tag.rank .E6) → Fin (Tag.rank .E6)) i := by
  intro i; fin_cases i <;> decide +kernel

theorem rho_apply (γ : E6V) (i : Fin (Tag.rank .E6)) : rho γ i = γ (rhoPerm.symm i) := rfl

/-- Long F₄ roots are those with even coefficients on the two short simple roots. -/
@[expose] def IsLongF4 (β : F4V) : Prop := β 2 % 2 = 0 ∧ β 3 % 2 = 0

instance (β : F4V) : Decidable (IsLongF4 β) := inferInstanceAs (Decidable (β 2 % 2 = 0 ∧ β 3 % 2 = 0))

/-- An E₆ root is `rho`-fixed iff its image is a long F₄ root. -/
theorem rho_eq_iff_long : ∀ α, IsRoot .E6 α → (rho α = α ↔ IsLongF4 (proj α)) := by
  rw [forall_e6]; decide +kernel

/-- For a long root β, the fibre of `proj` is a single `rho`-fixed root. -/
theorem fibre_long : ∀ β, IsRoot .F4 β → IsLongF4 β →
    ∃ α, IsRoot .E6 α ∧ rho α = α ∧ proj α = β ∧
      ∀ α', IsRoot .E6 α' → proj α' = β → α' = α := by
  rw [forall_f4]
  intro β hβ hl
  have hβ' := mem_f4L_iff.1 hβ
  obtain ⟨α, hα, rfl⟩ := exists_proj_eq hβ'
  refine ⟨α, hα, (rho_eq_iff_long α hα).2 hl, rfl, fun α' hα' h => ?_⟩
  rcases (proj_eq_proj_iff hα hα').1 h.symm with h1 | h1
  · exact h1
  · rw [h1]; exact ((rho_eq_iff_long α hα).2 hl)

/-- For a short root β, the fibre of `proj` is a pair `{α, rho α}` with `rho α ≠ α`. -/
theorem fibre_short : ∀ β, IsRoot .F4 β → ¬ IsLongF4 β →
    ∃ α, IsRoot .E6 α ∧ rho α ≠ α ∧ proj α = β ∧
      ∀ α', IsRoot .E6 α' → proj α' = β → α' = α ∨ α' = rho α := by
  intro β hβ hl
  obtain ⟨α, hα, rfl⟩ := exists_proj_eq hβ
  refine ⟨α, hα, fun h => hl ((rho_eq_iff_long α hα).1 h), rfl, fun α' hα' h => ?_⟩
  exact ((proj_eq_proj_iff hα hα').1 h.symm).imp id id

/-- Explicit lift of a long F₄ root to its `rho`-fixed E₆ root. -/
@[expose] def liftLong (β : F4V) : E6V := ![β 3 / 2, β 0, β 2 / 2, β 1, β 2 / 2, β 3 / 2]

theorem liftLong_spec : ∀ β, IsRoot .F4 β → IsLongF4 β →
    IsRoot .E6 (liftLong β) ∧ proj (liftLong β) = β ∧ rho (liftLong β) = liftLong β := by
  rw [forall_f4]
  have : ∀ β ∈ f4L, IsLongF4 β → (liftLong β ∈ e6L ∧ proj (liftLong β) = β ∧
      rho (liftLong β) = liftLong β) := by decide +kernel
  intro β hβ hl
  have := this β hβ hl
  exact ⟨mem_e6L_iff.1 this.1, this.2⟩

/-- Fixed E₆ roots are determined by their image, with the explicit formula. -/
theorem eq_liftLong : ∀ α, IsRoot .E6 α → rho α = α → α = liftLong (proj α) := by
  rw [forall_e6]; decide +kernel

/-- `proj` is injective on fixed roots. -/
theorem proj_injOn_fixed {α α' : E6V} (hα : IsRoot .E6 α) (hα' : IsRoot .E6 α')
    (h : rho α = α) (h' : rho α' = α') (hp : proj α = proj α') : α = α' := by
  rw [eq_liftLong α hα h, eq_liftLong α' hα' h', hp]

/-- A nonzero coefficient of an E₆ root is seen by `proj` (no cancellation). -/
theorem proj_ne_zero_of_ne_zero : ∀ α, IsRoot .E6 α → ∀ e, α e ≠ 0 → proj α (orbitMap e) ≠ 0 := by
  rw [forall_e6]; decide +kernel

/-- E₆ roots over F₄ roots supported on nodes `i, j` are supported on the orbits of `i, j`. -/
theorem e6_support {α : E6V} (hα : IsRoot .E6 α) {i j : Fin (Tag.rank .F4)}
    (h : ∀ c, c ≠ i → c ≠ j → proj α c = 0) (e : Fin (Tag.rank .E6))
    (hi : orbitMap e ≠ i) (hj : orbitMap e ≠ j) : α e = 0 := by
  by_contra hne
  exact proj_ne_zero_of_ne_zero α hα e hne (h _ hi hj)

/-- Both signs: roots are all-nonneg or all-nonpos (E₆). -/
theorem e6_nonneg_or_nonpos : ∀ α, IsRoot .E6 α → (∀ i, 0 ≤ α i) ∨ (∀ i, α i ≤ 0) := by
  rw [forall_e6]; decide +kernel

end CFSG.LeanEval.Ore.TwistedE6Core
