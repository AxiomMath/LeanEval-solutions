module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Basic
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.OutsideHasse
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ShortWeierstrass

set_option maxSynthPendingDepth 3

/-!
# Isomorphism classes of short Weierstrass curves (node C-O2)

In characteristic `≠ 2, 3` the `F`-isomorphisms between short curves `y² = x³ + ax + b` are the
scalings `(x, y) ↦ (u²x, u³y)`, acting on coefficients by `u • (a, b) = (u⁴a, u⁶b)`
(`u ∈ Fˣ`); the stabilizer of `(a, b)` is `Aut_F(E_{a,b})` (`2`, `4` or `6` elements).
Orbit–stabilizer: `traceCount t = (q - 1) ∑_{[E], a_E = t} 1/#Aut(E)`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `u • (a, b) = (u⁴a, u⁶b)`. -/
def scaleAB (u : Fˣ) (x : F × F) : F × F := ((u : F) ^ 4 * x.1, (u : F) ^ 6 * x.2)

/-- `#Aut_F(E_{a,b})`: the number of `u` with `u • (a, b) = (a, b)`. -/
def autCard (x : F × F) : ℕ := #{u : Fˣ | scaleAB u x = x}

set_option warn.classDefReducibility false in
/-- The scaling action (not an instance: `Fˣ` already acts componentwise on `F × F`). -/
def scaleAction : MulAction Fˣ (F × F) where
  smul := scaleAB
  one_smul x := by simp [HSMul.hSMul, SMul.smul, scaleAB]
  mul_smul u v x := by
    simp only [HSMul.hSMul, SMul.smul, scaleAB, Units.val_mul]
    ext <;> simp <;> ring

lemma nonsing_scale (u : Fˣ) (x : F × F) :
    4 * (scaleAB u x).1 ^ 3 + 27 * (scaleAB u x).2 ^ 2 ≠ 0 ↔ 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 := by
  have hu : (u : F) ≠ 0 := u.ne_zero
  have : 4 * (scaleAB u x).1 ^ 3 + 27 * (scaleAB u x).2 ^ 2 =
      (u : F) ^ 12 * (4 * x.1 ^ 3 + 27 * x.2 ^ 2) := by
    simp only [scaleAB]; ring
  rw [this]
  simp [hu]

lemma traceFrob_scale (h2 : (2 : F) ≠ 0) (u : Fˣ) (x : F × F)
    (h : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) :
    traceFrob (shortW (scaleAB u x).1 (scaleAB u x).2) = traceFrob (shortW x.1 x.2) := by
  haveI := isElliptic_shortW h2 x.1 x.2 h
  have e : (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F) • shortW x.1 x.2 =
      shortW (scaleAB u x).1 (scaleAB u x).2 := by
    ext <;> simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, shortW, scaleAB]
  rw [← e]
  exact traceFrob_variableChange _ _

/-- Orbit–stabilizer with a complete set of representatives (strong form of node C-O2). There is a set `X` of representatives of the
`F`-isomorphism classes of nonsingular short curves with trace `t`, and
`traceCount t = (q - 1) ∑_{x ∈ X} 1/#Aut(x)`. -/
theorem exists_reps_traceCount_complete (h2 : (2 : F) ≠ 0) (t : ℤ) :
    ∃ X : Finset (F × F),
      (∀ x ∈ X, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t) ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ u : Fˣ, scaleAB u x = y → x = y) ∧
      (∀ y : F × F, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 → traceFrob (shortW y.1 y.2) = t →
        ∃ x ∈ X, ∃ u : Fˣ, scaleAB u x = y) ∧
      (traceCount F t : ℚ) = ((Fintype.card F : ℚ) - 1) * ∑ x ∈ X, 1 / (autCard x : ℚ) := by
  classical
  letI : SMul Fˣ (F × F) := ⟨scaleAB⟩
  letI : MulAction Fˣ (F × F) := scaleAction
  set S : Finset (F × F) :=
    {x | 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t} with hS
  have hSmem : ∀ x, x ∈ S ↔ 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t := by
    intro x; simp [hS]
  have hsm : ∀ (u : Fˣ) (x : F × F), u • x = scaleAB u x := fun _ _ => rfl
  have hSinv : ∀ (u : Fˣ) x, x ∈ S → u • x ∈ S := by
    intro u x hx
    rw [hSmem] at hx ⊢
    rw [hsm]
    exact ⟨(nonsing_scale u x).2 hx.1, by
      have := traceFrob_scale h2 u x hx.1
      exact this.trans hx.2⟩
  -- representative of the orbit
  let r : F × F → F × F := fun x => Quotient.out (Quotient.mk (MulAction.orbitRel Fˣ (F × F)) x)
  have hr1 : ∀ x, ∃ u : Fˣ, u • x = r x := by
    intro x
    have := Quotient.exact (s := MulAction.orbitRel Fˣ (F × F))
      (Quotient.out_eq (Quotient.mk (MulAction.orbitRel Fˣ (F × F)) x))
    have h := MulAction.orbitRel_apply.1 this
    rw [MulAction.mem_orbit_iff] at h
    exact h
  have hr2 : ∀ (u : Fˣ) x, r (u • x) = r x := by
    intro u x
    have : (Quotient.mk (MulAction.orbitRel Fˣ (F × F)) (u • x)) =
        Quotient.mk (MulAction.orbitRel Fˣ (F × F)) x := by
      apply Quotient.sound
      exact MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨u, rfl⟩)
    simp only [r, this]
  have hrr : ∀ x, r (r x) = r x := by
    intro x
    obtain ⟨u, hu⟩ := hr1 x
    calc r (r x) = r (u • x) := by rw [hu]
      _ = r x := hr2 u x
  have hrS : ∀ x ∈ S, r x ∈ S := by
    intro x hx
    obtain ⟨u, hu⟩ := hr1 x
    rw [← hu]; exact hSinv u x hx
  refine ⟨S.image r, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact (hSmem _).1 (hrS y hy)
  · intro x hx y hy u hu
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
    have hu' : u • r a = r b := hu
    have := hr2 u (r a)
    rw [hu', hrr, hrr] at this
    exact this.symm
  · intro y hy ht
    have yS : y ∈ S := (hSmem y).2 ⟨hy, ht⟩
    obtain ⟨u, hu⟩ := hr1 y
    refine ⟨r y, Finset.mem_image_of_mem r yS, u⁻¹, ?_⟩
    rw [← hu]
    exact inv_smul_smul u y
  · have hq : (Fintype.card F : ℚ) - 1 = ((Fintype.card F - 1 : ℕ) : ℚ) := by
      have : 1 ≤ Fintype.card F := Fintype.card_pos
      push_cast [this]; ring
    have hfib : ∀ x ∈ S.image r,
        ((S.filter (fun y => r y = x)).card) * autCard x = Fintype.card F - 1 := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      set x := r z with hxdef
      have hxS : x ∈ S := hrS z hz
      have hxx : r x = x := hrr z
      have hset : (MulAction.orbit Fˣ x : Set (F × F)) = ↑(S.filter (fun y => r y = x)) := by
        ext y
        simp only [MulAction.mem_orbit_iff, Finset.coe_filter, Set.mem_setOf_eq]
        constructor
        · rintro ⟨u, rfl⟩
          exact ⟨hSinv u x hxS, by rw [hr2, hxx]⟩
        · rintro ⟨hyS, hy⟩
          obtain ⟨u, hu⟩ := hr1 y
          refine ⟨u⁻¹, ?_⟩
          rw [← hy, ← hu]; exact inv_smul_smul u y
      have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Fˣ x
      have hc1 : Nat.card (MulAction.orbit Fˣ x) = (S.filter (fun y => r y = x)).card := by
        rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      have hc2 : Nat.card (MulAction.stabilizer Fˣ x) = autCard x := by
        rw [Nat.card_eq_fintype_card, autCard]
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun u => MulAction.mem_stabilizer_iff)
      simp only [← Nat.card_eq_fintype_card] at h1
      have h1' : (S.filter (fun y => r y = x)).card * autCard x = Nat.card Fˣ := by
        rw [← hc1, ← hc2]; exact h1
      rw [Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units] at h1'
      exact h1'
    have hcard : (traceCount F t : ℚ) = ∑ x ∈ S.image r, ((S.filter (fun y => r y = x)).card : ℚ) := by
      have : traceCount F t = S.card := rfl
      rw [this, Finset.card_eq_sum_card_image r S]
      push_cast; rfl
    rw [hcard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h := hfib x hx
    have hpos : (autCard x : ℚ) ≠ 0 := by
      intro h0
      have h0' : autCard x = 0 := by exact_mod_cast h0
      rw [h0'] at h
      have : 2 ≤ Fintype.card F := Fintype.one_lt_card
      simp at h; omega
    have h' : ((S.filter (fun y => r y = x)).card : ℚ) * autCard x = ((Fintype.card F - 1 : ℕ) : ℚ) := by
      exact_mod_cast h
    rw [hq, ← h']
    field_simp

/-- **Node C-O2 (orbit–stabilizer).** There is a set `X` of representatives of the
`F`-isomorphism classes of nonsingular short curves with trace `t`, and
`traceCount t = (q - 1) ∑_{x ∈ X} 1/#Aut(x)`. -/
theorem exists_reps_traceCount (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (t : ℤ) :
    ∃ X : Finset (F × F),
      (∀ x ∈ X, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t) ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ u : Fˣ, scaleAB u x = y → x = y) ∧
      (traceCount F t : ℚ) = ((Fintype.card F : ℚ) - 1) * ∑ x ∈ X, 1 / (autCard x : ℚ) := by
  obtain ⟨X, h1, h2', -, h4⟩ := exists_reps_traceCount_complete h2 t
  exact ⟨X, h1, h2', h4⟩

end RamanujanPetersson
