module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement

/-!
# 9-layer: abstract group-theoretic counting lemmas
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Pointwise

theorem card_eq_card_class_mul {G : Type*} [Group G] [Finite G] (x : G) (O : Finset G)
    (hO : ∀ y, y ∈ O ↔ ∃ c : G, c * x * c⁻¹ = y) :
    Nat.card G = O.card * Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  set H := Subgroup.centralizer ({x} : Set G) with hH
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup H]
  congr 1
  have hmem : ∀ h : G, h ∈ H ↔ h * x = x * h := by
    intro h; rw [hH, Subgroup.mem_centralizer_iff]; simp [eq_comm]
  let f : G ⧸ H → O := Quotient.lift (fun c => (⟨c * x * c⁻¹, (hO _).2 ⟨c, rfl⟩⟩ : O)) (by
    intro a b hab
    have hab' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.1 hab
    rw [hmem] at hab'
    apply Subtype.ext
    show a * x * a⁻¹ = b * x * b⁻¹
    have : b = a * (a⁻¹ * b) := by group
    rw [this]
    have h2 : (a⁻¹ * b) * x * (a⁻¹ * b)⁻¹ = x := by
      rw [mul_inv_eq_iff_eq_mul, hab']
    calc a * x * a⁻¹ = a * ((a⁻¹ * b) * x * (a⁻¹ * b)⁻¹) * a⁻¹ := by rw [h2]
      _ = a * (a⁻¹ * b) * x * (a * (a⁻¹ * b))⁻¹ := by group)
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b fun a b hab => ?_
      have : a * x * a⁻¹ = b * x * b⁻¹ := congrArg Subtype.val hab
      apply Quotient.sound
      apply QuotientGroup.leftRel_apply.2
      rw [hmem]
      have : a⁻¹ * (b * x * b⁻¹) * a = x := by rw [← this]; group
      calc a⁻¹ * b * x = (a⁻¹ * (b * x * b⁻¹) * a) * (a⁻¹ * b) := by group
        _ = x * (a⁻¹ * b) := by rw [this]
    · rintro ⟨y, hy⟩
      obtain ⟨c, hc⟩ := (hO y).1 hy
      exact ⟨Quotient.mk'' c, Subtype.ext hc⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf)]
  simp

/-- an orbit closed under conjugation by generators is closed under conjugation by the group -/
theorem conj_closed_of_gens {G : Type*} [Group G] [Finite G] (gens : Set G)
    (hgen : Subgroup.closure gens = ⊤) (O : Finset G)
    (hcl : ∀ y ∈ O, ∀ g ∈ gens, g * y * g⁻¹ ∈ O) :
    ∀ c : G, ∀ y ∈ O, c * y * c⁻¹ ∈ O := by
  have key : ∀ c ∈ Subgroup.closure gens, ∀ y ∈ O, c * y * c⁻¹ ∈ O := by
    intro c hc
    induction hc using Subgroup.closure_induction with
    | mem g hg => exact fun y hy => hcl y hy g hg
    | one => intro y hy; simpa using hy
    | mul a b _ _ ha hb =>
      intro y hy
      have := ha _ (hb y hy)
      simpa [mul_assoc] using this
    | inv a _ ha =>
      intro y hy
      -- conjugation by `a` is an injective self-map of the finite set `O`, hence onto
      let f : {z // z ∈ O} → {z // z ∈ O} := fun z => ⟨a * z.1 * a⁻¹, ha _ z.2⟩
      have hinj : Function.Injective f := by
        intro z w h
        apply Subtype.ext
        have := congrArg Subtype.val h
        simp only [f, mul_left_inj, mul_right_inj] at this
        exact this
      obtain ⟨z, hz⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨y, hy⟩
      have hz' := congrArg Subtype.val hz
      simp only [f] at hz'
      have : a⁻¹ * y * a = z.1 := by rw [← hz']; group
      rw [inv_inv]; rw [this]; exact z.2
  intro c y hy
  exact key c (by rw [hgen]; trivial) y hy

/-- the class of `x` is `O` -/
theorem class_eq_of_gens {G : Type*} [Group G] [Finite G] (gens : Set G)
    (hgen : Subgroup.closure gens = ⊤) (x : G) (O : Finset G) (hx : x ∈ O)
    (hcl : ∀ y ∈ O, ∀ g ∈ gens, g * y * g⁻¹ ∈ O) (hreach : ∀ y ∈ O, ∃ c : G, c * x * c⁻¹ = y) :
    Nat.card G = O.card * Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  refine card_eq_card_class_mul x O fun y => ⟨hreach y, ?_⟩
  rintro ⟨c, rfl⟩
  exact conj_closed_of_gens gens hgen O hcl c x hx

theorem closure_subset_of_cayley {G : Type*} [Group G] [Finite G] (gens : Set G) (L : Finset G)
    (h1 : (1 : G) ∈ L) (hcl : ∀ y ∈ L, ∀ g ∈ gens, y * g ∈ L) :
    ∀ z ∈ Subgroup.closure gens, z ∈ L := by
  intro z hz
  have hz' : z ∈ Submonoid.closure gens := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]; exact hz
  clear hz
  induction hz' using Submonoid.closure_induction_right with
  | one => exact h1
  | mul_right a _ b hb ha => exact hcl a ha b hb

/-- Cayley-graph counting: a finite set `L ∋ 1` closed under right multiplication by the generators
and contained in their closure is the subgroup they generate -/
theorem card_closure_of_cayley {G : Type*} [Group G] [Finite G] (gens : Set G) (L : Finset G)
    (h1 : (1 : G) ∈ L) (hcl : ∀ y ∈ L, ∀ g ∈ gens, y * g ∈ L)
    (hreach : ∀ y ∈ L, y ∈ Subgroup.closure gens) :
    Nat.card (Subgroup.closure gens) = L.card := by
  have hsub := closure_subset_of_cayley gens L h1 hcl
  have : (Subgroup.closure gens : Set G) = (L : Set G) := by
    ext z; exact ⟨fun hz => hsub z hz, fun hz => hreach z hz⟩
  calc Nat.card (Subgroup.closure gens) = Nat.card ((Subgroup.closure gens : Set G)) := rfl
    _ = Nat.card ((L : Set G)) := by rw [this]
    _ = L.card := by simp [Nat.card_eq_fintype_card]

end CFSG.LeanEval.Ore.B3B
