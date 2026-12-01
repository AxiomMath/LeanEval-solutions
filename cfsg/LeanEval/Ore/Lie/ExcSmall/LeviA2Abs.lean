module

public import CFSG.LinearAlgebra.DesarguesianPlanes.SteinbergRecognition

/-!
# Abstract reduction of the `SL₃` Steinberg commutator relations to nine canonical ones

Let `F i j c` (`i ≠ j`) be a family in a group `G`.  If two elements `g₁, g₂` conjugate the family
by the transpositions `(0 1)` and `(1 2)` with signs `e i * e j` (as in `SL₃`, `e² = 1`), then the
commutator relations for all valid index tuples follow from those with `i < j`, `k < l`.
-/

public section

namespace CFSG.LeanEval.Ore.ExcSmall.A2Abs

open scoped commutatorElement

variable {G : Type*} [Group G] {K : Type*} [Field K]

/-- Index tuples `(i, j, k, l)` of pairs of root elements `F i j`, `F k l` in `Fin 3`, indexing the `A₂` commutator relations. -/
abbrev T := Fin 3 × Fin 3 × Fin 3 × Fin 3

/-- The commutator relation for the index tuple `t = (i, j, k, l)`. -/
@[expose] def Rel (F : Fin 3 → Fin 3 → K → G) (t : T) : Prop :=
  ∀ c d : K, ⁅F t.1 t.2.1 c, F t.2.2.1 t.2.2.2 d⁆ =
    if t.2.1 = t.2.2.1 then F t.1 t.2.2.2 (c * d)
    else if t.1 = t.2.2.2 then F t.2.2.1 t.2.1 (-(c * d)) else 1

@[expose] def Valid (t : T) : Prop :=
  t.1 ≠ t.2.1 ∧ t.2.2.1 ≠ t.2.2.2 ∧ ¬ (t.2.2.1 = t.2.1 ∧ t.2.2.2 = t.1)

instance (t : T) : Decidable (Valid t) := by unfold Valid; infer_instance

@[expose] def sw01 (i : Fin 3) : Fin 3 := if i = 0 then 1 else if i = 1 then 0 else i
@[expose] def sw12 (i : Fin 3) : Fin 3 := if i = 1 then 2 else if i = 2 then 1 else i

theorem sw01_inj : Function.Injective sw01 := by decide
theorem sw12_inj : Function.Injective sw12 := by decide

@[expose] def actT (s : Fin 3 → Fin 3) (t : T) : T := (s t.1, s t.2.1, s t.2.2.1, s t.2.2.2)

theorem Valid.act {s : Fin 3 → Fin 3} (hs : Function.Injective s) {t : T} (h : Valid t) :
    Valid (actT s t) := by
  obtain ⟨i, j, k, l⟩ := t
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun e => h1 (hs e), fun e => h2 (hs e), fun ⟨e1, e2⟩ => h3 ⟨hs e1, hs e2⟩⟩

theorem Rel.act {F : Fin 3 → Fin 3 → K → G} (g : G) {s : Fin 3 → Fin 3}
    (hs : Function.Injective s) (e : Fin 3 → K) (he : ∀ i, e i * e i = 1)
    (hconj : ∀ i j, i ≠ j → ∀ c, g * F i j c * g⁻¹ = F (s i) (s j) (e i * e j * c))
    {t : T} (hv : Valid t) (h : Rel F t) : Rel F (actT s t) := by
  obtain ⟨i, j, k, l⟩ := t
  obtain ⟨h1, h2, h3⟩ := hv
  intro c d
  simp only [actT]
  have key : ∀ a b : G, g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆ := by
    intro a b; simp only [commutatorElement_def]; group
  set c₀ := e i * e j * c with hc₀
  set d₀ := e k * e l * d with hd₀
  have hc : e i * e j * c₀ = c := by
    rw [hc₀, ← mul_assoc, show e i * e j * (e i * e j) = (e i * e i) * (e j * e j) by ring,
      he, he, one_mul, one_mul]
  have hd : e k * e l * d₀ = d := by
    rw [hd₀, ← mul_assoc, show e k * e l * (e k * e l) = (e k * e k) * (e l * e l) by ring,
      he, he, one_mul, one_mul]
  have h0 := congrArg (fun x => g * x * g⁻¹) (h c₀ d₀)
  simp only at h0
  rw [key, hconj i j h1, hconj k l h2, hc, hd] at h0
  rw [h0]
  by_cases hjk : j = k
  · subst hjk
    have hil : i ≠ l := fun e' => h3 ⟨rfl, e'.symm⟩
    simp only [if_true]
    rw [hconj i l hil]
    congr 1
    have : e i * e l * (c₀ * d₀) = c * d * ((e i * e i) * (e j * e j) * (e l * e l)) := by
      rw [hc₀, hd₀]; ring
    rw [this, he, he, he]; ring
  · have hsjk : s j ≠ s k := fun e' => hjk (hs e')
    by_cases hil : i = l
    · subst hil
      simp only [hjk, hsjk, if_false, if_true]
      rw [hconj k j (Ne.symm hjk)]
      congr 1
      have : e k * e j * (-(c₀ * d₀)) = -(c * d * ((e i * e i) * (e j * e j) * (e k * e k))) := by
        rw [hc₀, hd₀]; ring
      rw [this, he, he, he]; ring
    · have hsil : s i ≠ s l := fun e' => hil (hs e')
      simp only [hjk, hsjk, hil, hsil, if_false]
      simp

@[expose] def act2 : Bool → T → T
  | false, t => actT sw01 t
  | true, t => actT sw12 t

@[expose] def actList : List Bool → T → T
  | [], t => t
  | b :: l, t => act2 b (actList l t)

@[expose] def canon : List T :=
  [(0, 1, 0, 1), (0, 1, 0, 2), (0, 1, 1, 2), (0, 2, 0, 1), (0, 2, 0, 2), (0, 2, 1, 2),
    (1, 2, 0, 1), (1, 2, 0, 2), (1, 2, 1, 2)]

@[expose] def words : List (List Bool) :=
  [[], [false], [true], [false, true], [true, false], [false, true, false], [true, false, true]]

theorem reach : ∀ t : T, Valid t → ∃ v ∈ words, ∃ q ∈ canon, actList v q = t := by decide

theorem Valid.actList {t : T} (h : Valid t) : ∀ v : List Bool, Valid (actList v t)
  | [] => h
  | b :: l => by
    have := Valid.actList h l
    cases b
    · exact Valid.act sw01_inj this
    · exact Valid.act sw12_inj this

theorem Rel.actList {F : Fin 3 → Fin 3 → K → G} (g₁ g₂ : G) (e₁ e₂ : Fin 3 → K)
    (he₁ : ∀ i, e₁ i * e₁ i = 1) (he₂ : ∀ i, e₂ i * e₂ i = 1)
    (hc₁ : ∀ i j, i ≠ j → ∀ c, g₁ * F i j c * g₁⁻¹ = F (sw01 i) (sw01 j) (e₁ i * e₁ j * c))
    (hc₂ : ∀ i j, i ≠ j → ∀ c, g₂ * F i j c * g₂⁻¹ = F (sw12 i) (sw12 j) (e₂ i * e₂ j * c))
    {t : T} (hv : Valid t) (h : Rel F t) : ∀ v : List Bool, Rel F (actList v t)
  | [] => h
  | b :: l => by
    have ih := Rel.actList g₁ g₂ e₁ e₂ he₁ he₂ hc₁ hc₂ hv h l
    have hvl := Valid.actList hv l
    cases b
    · exact Rel.act g₁ sw01_inj e₁ he₁ hc₁ hvl ih
    · exact Rel.act g₂ sw12_inj e₂ he₂ hc₂ hvl ih

theorem rel_all {F : Fin 3 → Fin 3 → K → G} (g₁ g₂ : G) (e₁ e₂ : Fin 3 → K)
    (he₁ : ∀ i, e₁ i * e₁ i = 1) (he₂ : ∀ i, e₂ i * e₂ i = 1)
    (hc₁ : ∀ i j, i ≠ j → ∀ c, g₁ * F i j c * g₁⁻¹ = F (sw01 i) (sw01 j) (e₁ i * e₁ j * c))
    (hc₂ : ∀ i j, i ≠ j → ∀ c, g₂ * F i j c * g₂⁻¹ = F (sw12 i) (sw12 j) (e₂ i * e₂ j * c))
    (base : ∀ q ∈ canon, Rel F q) {t : T} (hv : Valid t) : Rel F t := by
  obtain ⟨v, -, q, hq, rfl⟩ := reach t hv
  have hqv : Valid q := by
    have : ∀ q ∈ canon, Valid q := by decide
    exact this q hq
  exact Rel.actList g₁ g₂ e₁ e₂ he₁ he₂ hc₁ hc₂ hqv (base q hq) v

end CFSG.LeanEval.Ore.ExcSmall.A2Abs
