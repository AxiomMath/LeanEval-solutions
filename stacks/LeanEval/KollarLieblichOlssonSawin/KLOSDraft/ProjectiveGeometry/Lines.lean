module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Lines in projective space, in terms of vectors

Basic collinearity facts used in the proof of the fundamental theorem of projective geometry.
-/

@[expose] public noncomputable section

universe u v

namespace KLOS

open Projectivization

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Three points of a projective space are collinear if their representatives span a subspace
of dimension at most two. -/
def ProjCollinear (p q r : Projectivization K V) : Prop :=
  Module.finrank K (Submodule.span K {p.rep, q.rep, r.rep}) ≤ 2

/-- Two vectors are linearly independent. -/
def LI2 (K : Type u) {V : Type v} [Field K] [AddCommGroup V] [Module K V] (u v : V) : Prop := ∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0

/-- Three vectors are linearly independent. -/
def LI3 (K : Type u) {V : Type v} [Field K] [AddCommGroup V] [Module K V] (u v w : V) : Prop :=
  ∀ a b c : K, a • u + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0

lemma LI2.ne_zero_left {u v : V} (h : LI2 K u v) : u ≠ 0 := by
  intro hu
  have := h 1 0 (by simp [hu])
  simp at this

lemma LI2.ne_zero_right {u v : V} (h : LI2 K u v) : v ≠ 0 := by
  intro hv
  have := h 0 1 (by simp [hv])
  simp at this

lemma LI2.symm {u v : V} (h : LI2 K u v) : LI2 K v u := by
  intro a b hab
  obtain ⟨h1, h2⟩ := h b a (by rw [add_comm]; exact hab)
  exact ⟨h2, h1⟩

lemma LI3.li2_left {u v w : V} (h : LI3 K u v w) : LI2 K u v := by
  intro a b hab
  have := h a b 0 (by simpa using hab)
  exact ⟨this.1, this.2.1⟩

lemma LI3.li2_right {u v w : V} (h : LI3 K u v w) : LI2 K v w := by
  intro a b hab
  have := h 0 a b (by simpa using hab)
  exact ⟨this.2.1, this.2.2⟩

lemma LI3.li2_outer {u v w : V} (h : LI3 K u v w) : LI2 K u w := by
  intro a b hab
  have := h a 0 b (by simpa using hab)
  exact ⟨this.1, this.2.2⟩

/-- Representatives of `mk` are nonzero multiples of the vector. -/
lemma rep_mk_eq_smul (u : V) (hu : u ≠ 0) : ∃ c : K, c ≠ 0 ∧ (mk K u hu).rep = c • u := by
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep K u hu
  exact ⟨c, c.ne_zero, hc.symm⟩

lemma span_rep_mk_triple (u v w : V) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    Submodule.span K {(mk K u hu).rep, (mk K v hv).rep, (mk K w hw).rep} =
      Submodule.span K {u, v, w} := by
  obtain ⟨c, hc, h1⟩ := rep_mk_eq_smul (K := K) u hu
  obtain ⟨d, hd, h2⟩ := rep_mk_eq_smul (K := K) v hv
  obtain ⟨e, he, h3⟩ := rep_mk_eq_smul (K := K) w hw
  rw [h1, h2, h3]
  simp only [Submodule.span_insert]
  rw [Submodule.span_singleton_smul_eq (Ne.isUnit hc), Submodule.span_singleton_smul_eq (Ne.isUnit hd),
    Submodule.span_singleton_smul_eq (Ne.isUnit he)]

lemma li2_iff_ne {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    LI2 K u v ↔ mk K u hu ≠ mk K v hv := by
  rw [Ne, mk_eq_mk_iff' K u v hu hv]
  constructor
  · rintro h ⟨a, ha⟩
    have := h 1 (-a) (by rw [one_smul, neg_smul, ← ha, add_neg_cancel])
    simp at this
  · intro h a b hab
    by_cases ha : a = 0
    · subst ha
      simp only [zero_smul, zero_add, smul_eq_zero] at hab
      rcases hab with hab | hab
      · exact ⟨rfl, hab⟩
      · exact absurd hab hv
    · exfalso
      apply h
      refine ⟨-(b / a), ?_⟩
      have h1 : a • u = -(b • v) := eq_neg_of_add_eq_zero_left hab
      have h2 : u = a⁻¹ • (-(b • v)) := by
        rw [← h1, smul_smul, inv_mul_cancel₀ ha, one_smul]
      rw [h2, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]

lemma li2_iff_linearIndependent {u v : V} : LI2 K u v ↔ LinearIndependent K ![u, v] :=
  (LinearIndependent.pair_iff).symm

lemma finrank_triple_le_two_iff {u v w : V} (huv : LI2 K u v) :
    Module.finrank K (Submodule.span K {u, v, w}) ≤ 2 ↔ ∃ a b : K, w = a • u + b • v := by
  classical
  have hle : Submodule.span K {u, v} ≤ Submodule.span K {u, v, w} :=
    Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto)
  haveI : FiniteDimensional K (Submodule.span K {u, v, w}) :=
    FiniteDimensional.span_of_finite K (Set.toFinite _)
  constructor
  · intro h
    have hli := li2_iff_linearIndependent.1 huv
    have h2 : Module.finrank K (Submodule.span K {u, v}) = 2 := by
      have := finrank_span_eq_card hli
      have hr : Set.range ![u, v] = {u, v} := by
        ext x; simp [Fin.exists_fin_two, eq_comm]; tauto
      rw [hr] at this
      simpa using this
    have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hw' : w ∈ Submodule.span K {u, v} := by
      rw [heq]; exact Submodule.subset_span (by simp)
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hw'
    exact ⟨a, b, hab.symm⟩
  · intro h
    have : Submodule.span K {u, v, w} = Submodule.span K {u, v} := by
      apply le_antisymm
      · apply Submodule.span_le.2
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · obtain ⟨a, b, rfl⟩ := h
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · exact hle.trans' le_rfl
    rw [this]
    calc Module.finrank K (Submodule.span K {u, v})
        ≤ (({u, v} : Finset V)).card := by
          have := finrank_span_finset_le_card (R := K) ({u, v} : Finset V)
          simp only [Finset.coe_insert, Finset.coe_singleton] at this
          exact this
      _ ≤ 2 := Finset.card_le_two

lemma finrank_span_pair {u v : V} (huv : LI2 K u v) :
    Module.finrank K (Submodule.span K {u, v}) = 2 := by
  have := finrank_span_eq_card (li2_iff_linearIndependent.1 huv)
  have hr : Set.range ![u, v] = {u, v} := by
    ext x; simp [Fin.exists_fin_two, eq_comm]; tauto
  rw [hr] at this
  simpa using this

lemma mem_span_pair_iff {u v x : V} :
    x ∈ Submodule.span K {u, v} ↔ ∃ a b : K, x = a • u + b • v := by
  rw [Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ => ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.symm⟩⟩

lemma projCollinear_iff_mk {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : LI2 K u v) :
    ProjCollinear (mk K u hu) (mk K v hv) (mk K w hw) ↔ ∃ a b : K, w = a • u + b • v := by
  unfold ProjCollinear
  rw [span_rep_mk_triple u v w hu hv hw]
  exact finrank_triple_le_two_iff huv

lemma projCollinear_iff {p q r : Projectivization K V} (hpq : p ≠ q) :
    ProjCollinear p q r ↔ ∃ a b : K, r.rep = a • p.rep + b • q.rep := by
  unfold ProjCollinear
  exact finrank_triple_le_two_iff (li2_iff_linearIndependent.2
    (linearIndependent_pair_iff_ne.2 hpq))

/-- Coefficient triples against an independent triple. -/
abbrev cm {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] (u v w : V)
    (a b c : K) : V := a • u + b • v + c • w

lemma LI3.ne_zero_comb {u v w : V} (li : LI3 K u v w) {a b c : K} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    a • u + b • v + c • w ≠ 0 := by
  intro h0
  obtain ⟨h1, h2, h3⟩ := li a b c h0
  tauto

lemma LI3.li2_comb {u v w : V} (li : LI3 K u v w) {a1 b1 c1 a2 b2 c2 : K}
    (h : b1 * c2 - b2 * c1 ≠ 0 ∨ a1 * c2 - a2 * c1 ≠ 0 ∨ a1 * b2 - a2 * b1 ≠ 0) :
    LI2 K (a1 • u + b1 • v + c1 • w) (a2 • u + b2 • v + c2 • w) := by
  intro s t hst
  obtain ⟨e1, e2, e3⟩ := li (s * a1 + t * a2) (s * b1 + t * b2) (s * c1 + t * c2)
    (by rw [← hst]; module)
  rcases h with h | h | h
  · constructor
    · apply mul_left_cancel₀ h; linear_combination (c2) * e2 - b2 * e3
    · apply mul_left_cancel₀ h; linear_combination (-c1) * e2 + b1 * e3
  · constructor
    · apply mul_left_cancel₀ h; linear_combination (c2) * e1 - a2 * e3
    · apply mul_left_cancel₀ h; linear_combination (-c1) * e1 + a1 * e3
  · constructor
    · apply mul_left_cancel₀ h; linear_combination (b2) * e1 - a2 * e2
    · apply mul_left_cancel₀ h; linear_combination (-b1) * e1 + a1 * e2

lemma LI3.li3_comb {u v w : V} (li : LI3 K u v w) {a1 b1 c1 a2 b2 c2 a3 b3 c3 : K}
    (h : a1 * (b2 * c3 - b3 * c2) - b1 * (a2 * c3 - a3 * c2) + c1 * (a2 * b3 - a3 * b2) ≠ 0) :
    LI3 K (a1 • u + b1 • v + c1 • w) (a2 • u + b2 • v + c2 • w) (a3 • u + b3 • v + c3 • w) := by
  intro s t r hstr
  obtain ⟨e1, e2, e3⟩ := li (s * a1 + t * a2 + r * a3) (s * b1 + t * b2 + r * b3)
    (s * c1 + t * c2 + r * c3) (by rw [← hstr]; module)
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ h
    linear_combination (b2 * c3 - b3 * c2) * e1 - (a2 * c3 - a3 * c2) * e2 +
      (a2 * b3 - a3 * b2) * e3
  · apply mul_left_cancel₀ h
    linear_combination (-(b1 * c3 - b3 * c1)) * e1 + (a1 * c3 - a3 * c1) * e2 -
      (a1 * b3 - a3 * b1) * e3
  · apply mul_left_cancel₀ h
    linear_combination (b1 * c2 - b2 * c1) * e1 - (a1 * c2 - a2 * c1) * e2 +
      (a1 * b2 - a2 * b1) * e3

lemma LI3.swap23 {u v w : V} (h : LI3 K u v w) : LI3 K u w v := by
  intro a b c hh
  obtain ⟨h1, h2, h3⟩ := h a c b (by rw [← hh]; module)
  exact ⟨h1, h3, h2⟩

lemma LI3.swap12 {u v w : V} (h : LI3 K u v w) : LI3 K v u w := by
  intro a b c hh
  obtain ⟨h1, h2, h3⟩ := h b a c (by rw [← hh]; module)
  exact ⟨h2, h1, h3⟩

lemma LI3.ne_of {u v w : V} (li : LI3 K u v w) (a b c : K) {x : V}
    (hx : x = a • u + b • v + c • w) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : x ≠ 0 :=
  hx ▸ li.ne_zero_comb h

lemma LI3.li2_of {u v w : V} (li : LI3 K u v w) (a1 b1 c1 a2 b2 c2 : K) {p q : V}
    (hp : p = a1 • u + b1 • v + c1 • w) (hq : q = a2 • u + b2 • v + c2 • w)
    (h : b1 * c2 - b2 * c1 ≠ 0 ∨ a1 * c2 - a2 * c1 ≠ 0 ∨ a1 * b2 - a2 * b1 ≠ 0) : LI2 K p q :=
  hp ▸ hq ▸ li.li2_comb h

lemma LI3.li3_of {u v w : V} (li : LI3 K u v w) (a1 b1 c1 a2 b2 c2 a3 b3 c3 : K) {p q r : V}
    (hp : p = a1 • u + b1 • v + c1 • w) (hq : q = a2 • u + b2 • v + c2 • w)
    (hr : r = a3 • u + b3 • v + c3 • w)
    (h : a1 * (b2 * c3 - b3 * c2) - b1 * (a2 * c3 - a3 * c2) + c1 * (a2 * b3 - a3 * b2) ≠ 0) :
    LI3 K p q r :=
  hp ▸ hq ▸ hr ▸ li.li3_comb h

lemma LI3.not_mem {p1 p2 p3 : V} (h : LI3 K p1 p2 p3) : ¬ ∃ s t : K, p3 = s • p1 + t • p2 := by
  rintro ⟨s, t, e⟩
  have := h s t (-1) (by rw [e]; module)
  simp at this

end KLOS

end
