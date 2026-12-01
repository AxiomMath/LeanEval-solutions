module

public import LeanEval.FiveTransitive.PattonSRBlock
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.Hom

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton.SR

open Matrix MulAction

variable {F : Type} [Field F] [Fintype F] {r : ℕ}

/-- `uG` as an additive homomorphism. -/
def uHom (r : ℕ) (F : Type) [Field F] : PP r F →+ Additive (GS r F) :=
  AddMonoidHom.mk' (fun X => Additive.ofMul (uG X)) (fun X Y => congrArg Additive.ofMul (uG_add X Y))

section Act

variable (H : Subgroup (GS r F))

/-- `V₂` acts on `G/H`. -/
@[instance_reducible] def actP : AddAction (PP r F) (GS r F ⧸ H) := AddAction.compHom _ (uHom r F)

attribute [local instance] actP

theorem vadd_def (X : PP r F) (y : GS r F ⧸ H) : X +ᵥ y = uG X • y := rfl

theorem mem_stab_mk (X : PP r F) (x : GS r F) :
    X ∈ AddAction.stabilizer (PP r F) (x : GS r F ⧸ H) ↔ x⁻¹ * uG X * x ∈ H := by
  rw [AddAction.mem_stabilizer_iff, vadd_def, MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq]
  simp [mul_assoc]

/-- Hypothesis: no conjugate of `H` contains a nonidentity "rank one" element of `V₂`. -/
def NoRankOne : Prop :=
  ∀ (x : GS r F) (a : Fin 2 → F) (b : Fin r → F), a ≠ 0 → b ≠ 0 → x⁻¹ * uG (vecMulVec a b) * x ∉ H

theorem not_rank_one (hnt : NoRankOne H) (y : GS r F ⧸ H) (a : Fin 2 → F) (b : Fin r → F) (ha : a ≠ 0)
    (hb : b ≠ 0) : vecMulVec a b ∉ AddAction.stabilizer (PP r F) y := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  rw [mem_stab_mk]
  exact hnt x a b ha hb

theorem eq_zero_of_row0 (hnt : NoRankOne H) (y : GS r F ⧸ H) (X : PP r F)
    (hX : X ∈ AddAction.stabilizer (PP r F) y) (h0 : X 0 = 0) : X = 0 := by
  by_contra hne
  have hX1 : X 1 ≠ 0 := by
    intro h1
    apply hne
    ext i j
    fin_cases i
    · simp [h0]
    · simp [h1]
  apply not_rank_one H hnt y (Pi.single 1 1) (X 1) _ hX1
  · convert hX using 1
    ext i j
    fin_cases i
    · simp [h0, vecMulVec_apply]
    · simp [vecMulVec_apply]
  · intro h
    have := congrFun h 1
    simp at this

theorem card_stab_le (hnt : NoRankOne H) (y : GS r F ⧸ H) :
    Nat.card (AddAction.stabilizer (PP r F) y) ≤ Fintype.card F ^ r := by
  have hinj : Function.Injective
      (fun X : AddAction.stabilizer (PP r F) y => (X.1 0 : Fin r → F)) := by
    intro X Y hXY
    apply Subtype.ext
    have hs : X.1 - Y.1 ∈ AddAction.stabilizer (PP r F) y := sub_mem X.2 Y.2
    have := eq_zero_of_row0 H hnt y _ hs (by ext j; simp [Matrix.sub_apply, congrFun hXY j])
    exact sub_eq_zero.mp this
  have := Nat.card_le_card_of_injective _ hinj
  simpa [Nat.card_eq_fintype_card] using this

theorem stab_vadd (y : GS r F ⧸ H) (Z : PP r F) :
    AddAction.stabilizer (PP r F) (Z +ᵥ y) = AddAction.stabilizer (PP r F) y := by
  ext X
  have hc : X +ᵥ (Z +ᵥ y) = Z +ᵥ (X +ᵥ y) := by rw [vadd_vadd, vadd_vadd, add_comm]
  rw [AddAction.mem_stabilizer_iff, AddAction.mem_stabilizer_iff, hc]
  constructor
  · intro h; exact vadd_left_cancel Z h
  · intro h; rw [h]

theorem card_PP : Fintype.card (PP r F) = Fintype.card F ^ r * Fintype.card F ^ r := by
  have : Fintype.card (PP r F) = Fintype.card (Fin 2 → Fin r → F) := Fintype.card_congr (Equiv.refl _)
  rw [this]
  simp [Fintype.card_fun, sq]

theorem card_orbit_ge (hnt : NoRankOne H) (y : GS r F ⧸ H) :
    Fintype.card F ^ r ≤ Nat.card (AddAction.orbit (PP r F) y) := by
  classical
  have h1 := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (PP r F) y
  have h2 := card_stab_le H hnt y
  rw [Nat.card_eq_fintype_card] at h2 ⊢
  rw [card_PP] at h1
  have hpos : 0 < Fintype.card F ^ r := pow_pos Fintype.card_pos _
  by_contra hlt
  push Not at hlt
  have : Fintype.card (AddAction.orbit (PP r F) y) * Fintype.card (AddAction.stabilizer (PP r F) y)
      < Fintype.card F ^ r * Fintype.card F ^ r :=
    calc _ ≤ Fintype.card (AddAction.orbit (PP r F) y) * Fintype.card F ^ r :=
          Nat.mul_le_mul_left _ h2
      _ < _ := Nat.mul_lt_mul_of_pos_right hlt hpos
  omega

theorem card_orbit_mul_stab (y : GS r F ⧸ H) :
    Nat.card (AddAction.orbit (PP r F) y) * Nat.card (AddAction.stabilizer (PP r F) y) =
      Fintype.card F ^ r * Fintype.card F ^ r := by
  classical
  have h1 := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (PP r F) y
  rw [card_PP] at h1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h1

theorem card_orbit_ge' (hnt : NoRankOne H) (y : GS r F ⧸ H) :
    Fintype.card F ^ r ≤ Nat.card (AddAction.orbit (PP r F) y) := by
  have h1 := card_orbit_mul_stab H y
  have h2 := card_stab_le H hnt y
  have hpos : 0 < Fintype.card F ^ r := pow_pos Fintype.card_pos _
  by_contra hlt
  push Not at hlt
  have : Nat.card (AddAction.orbit (PP r F) y) * Nat.card (AddAction.stabilizer (PP r F) y)
      < Fintype.card F ^ r * Fintype.card F ^ r :=
    calc _ ≤ Nat.card (AddAction.orbit (PP r F) y) * Fintype.card F ^ r :=
          Nat.mul_le_mul_left _ h2
      _ < _ := Nat.mul_lt_mul_of_pos_right hlt hpos
  omega

theorem count_W (hnt : NoRankOne H) :
    (Set.range (fun y : GS r F ⧸ H => AddAction.stabilizer (PP r F) y)).ncard *
      Fintype.card F ^ r ≤ Nat.card (GS r F ⧸ H) := by
  classical
  haveI : Fintype (GS r F ⧸ H) := Fintype.ofFinite _
  have hr : Set.range (fun y : GS r F ⧸ H => AddAction.stabilizer (PP r F) y) =
      ↑(Finset.univ.image (fun y : GS r F ⧸ H => AddAction.stabilizer (PP r F) y)) := by
    simp
  rw [hr, Set.ncard_coe_finset, mul_comm, Nat.card_eq_fintype_card, ← Finset.card_univ]
  apply Finset.mul_card_image_le_card
  intro b hb
  obtain ⟨y0, -, rfl⟩ := Finset.mem_image.mp hb
  have hsub : (AddAction.orbit (PP r F) y0).toFinset ⊆
      Finset.univ.filter (fun a => AddAction.stabilizer (PP r F) a = AddAction.stabilizer (PP r F) y0) := by
    intro z hz
    rw [Set.mem_toFinset] at hz
    obtain ⟨Z, rfl⟩ := hz
    simp [stab_vadd]
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
  exact card_orbit_ge' H hnt y0

end Act

end CFSG.Applications.LeanEval.FiveTransitive.Patton.SR
