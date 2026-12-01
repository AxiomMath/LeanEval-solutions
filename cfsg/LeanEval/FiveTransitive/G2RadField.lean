module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open scoped Pointwise

variable {F : Type*} [Field F] [Finite F]

/-- The scalars preserving an additive subgroup `A` of a finite field form a subfield. -/
@[expose] def scalarField (A : AddSubgroup F) : Subfield F where
  carrier := {x | ∀ a ∈ A, x * a ∈ A}
  zero_mem' := fun a _ => by simpa using A.zero_mem
  one_mem' := fun a ha => by simpa using ha
  add_mem' := by
    intro x y hx hy a ha
    rw [add_mul]; exact A.add_mem (hx a ha) (hy a ha)
  neg_mem' := by
    intro x hx a ha
    rw [neg_mul]; exact A.neg_mem (hx a ha)
  mul_mem' := by
    intro x y hx hy a ha
    rw [mul_assoc]; exact hx _ (hy a ha)
  inv_mem' := by
    intro x hx a ha
    classical
    by_cases hx0 : x = 0
    · simp [hx0, A.zero_mem]
    let f : A → A := fun b => ⟨x * b, hx b b.2⟩
    have hinj : Function.Injective f := by
      intro b c h
      exact Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val h))
    obtain ⟨b, hb⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨a, ha⟩
    have : x * (b : F) = a := congrArg Subtype.val hb
    rw [← this, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
    exact b.2

theorem mem_scalarField {A : AddSubgroup F} {x : F} :
    x ∈ scalarField A ↔ ∀ a ∈ A, x * a ∈ A := Iff.rfl

/-- A proper additive subgroup `A` of a finite field has at least `|A|` distinct multiples
`u • A`, `u ∈ Fˣ`. -/
theorem card_le_card_orbit_units (A : AddSubgroup F) (hA : A ≠ ⊤) :
    Nat.card A ≤ Nat.card (MulAction.orbit Fˣ A) := by
  classical
  set L := scalarField A with hL
  let AS : Submodule L F :=
    { carrier := A
      add_mem' := fun {a b} ha hb => A.add_mem ha hb
      zero_mem' := A.zero_mem
      smul_mem' := fun c x hx => c.2 x hx }
  have hASlt : AS ≠ ⊤ := by
    intro h
    apply hA
    rw [eq_top_iff]
    intro x _
    have : x ∈ AS := by rw [h]; trivial
    exact this
  have hd := Submodule.finrank_lt hASlt
  have hcF := Module.natCard_eq_pow_finrank (K := L) (V := F)
  have hcA := Module.natCard_eq_pow_finrank (K := L) (V := AS)
  have hAcard : Nat.card AS = Nat.card A := rfl
  rw [hAcard] at hcA
  have hos : Nat.card (MulAction.orbit Fˣ A) * Nat.card (MulAction.stabilizer Fˣ A) = Nat.card Fˣ := by
    rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer]; exact Subgroup.index_mul_card _
  have hmemL : ∀ u : MulAction.stabilizer Fˣ A, ((u.1 : Fˣ) : F) ∈ L := by
    intro u a ha
    have h1 : (u.1 • A) = A := u.2
    have h2 : u.1 • a ∈ u.1 • A := AddSubgroup.smul_mem_pointwise_smul a u.1 A ha
    rw [h1] at h2
    rwa [Units.smul_def, smul_eq_mul] at h2
  have hstab : Nat.card (MulAction.stabilizer Fˣ A) + 1 ≤ Nat.card L := by
    let g : Option (MulAction.stabilizer Fˣ A) → L := fun o =>
      match o with
      | none => 0
      | some u => ⟨(u.1 : F), hmemL u⟩
    have hinj : Function.Injective g := by
      intro o p h
      rcases o with _ | u <;> rcases p with _ | v
      · rfl
      · exfalso
        have : ((v.1 : Fˣ) : F) = 0 := congrArg Subtype.val h.symm
        exact v.1.ne_zero this
      · exfalso
        have : ((u.1 : Fˣ) : F) = 0 := congrArg Subtype.val h
        exact u.1.ne_zero this
      · congr 1
        exact Subtype.ext (Units.ext (congrArg Subtype.val h))
    have := Nat.card_le_card_of_injective g hinj
    rwa [Finite.card_option] at this
  have hFu : Nat.card Fˣ + 1 = Nat.card F := by
    rw [Nat.card_units]; have : 0 < Nat.card F := Nat.card_pos; omega
  set s := Nat.card L
  set m := Module.finrank L AS
  set d := Module.finrank L F
  have hs : 2 ≤ s := by
    have : 1 < Nat.card L := Finite.one_lt_card
    omega
  have hP : 1 ≤ s ^ m := Nat.one_le_pow _ _ (by omega)
  have hpow : s ^ (m + 1) ≤ s ^ d := Nat.pow_le_pow_right (by omega) hd
  rw [pow_succ] at hpow
  rw [hcA]
  by_contra hcon
  push Not at hcon
  have hcon' : Nat.card (MulAction.orbit Fˣ A) + 1 ≤ s ^ m := hcon
  set o := Nat.card (MulAction.orbit Fˣ A)
  set t := Nat.card (MulAction.stabilizer Fˣ A)
  rw [← hcF] at hpow
  nlinarith

/-- Torus scaling of a root group `z : F → K` gives many conjugates of every proper subgroup. -/
theorem card_le_card_conj_of_scaling {K : Type*} [Group K] [Finite K]
    (z : Multiplicative F →* K) (hz : Function.Injective z)
    (hlam : ∀ lam : Fˣ, ∃ k : K, ∀ c : F,
      k * z (Multiplicative.ofAdd c) * k⁻¹ = z (Multiplicative.ofAdd ((lam : F) * c)))
    (Z0 : Subgroup K) (h0 : Z0 ≤ z.range) (hne : Z0 ≠ z.range) :
    Nat.card Z0 ≤ Nat.card (Set.range fun k : K => Z0.map (MulAut.conj k).toMonoidHom) := by
  classical
  let ψ : Subgroup K → AddSubgroup F := fun W => Subgroup.toAddSubgroup (W.comap z)
  have hψ : ∀ W c, c ∈ ψ W ↔ z (Multiplicative.ofAdd c) ∈ W := fun W c => Iff.rfl
  set A := ψ Z0 with hAdef
  have hAcard : Nat.card A = Nat.card Z0 := by
    have h1 : Nat.card ((Z0.comap z).map z) = Nat.card (Z0.comap z) :=
      Subgroup.card_map_of_injective hz
    rw [Subgroup.map_comap_eq_self h0] at h1
    rw [h1]
    exact Nat.card_congr (Equiv.refl _) |>.trans (Nat.card_congr (Equiv.refl _))
  have hAtop : A ≠ ⊤ := by
    intro h
    apply hne
    refine le_antisymm h0 ?_
    rintro _ ⟨x, rfl⟩
    have : Multiplicative.toAdd x ∈ A := by rw [h]; trivial
    exact (hψ Z0 _).1 this
  have hsub : (MulAction.orbit Fˣ A : Set (AddSubgroup F)) ⊆
      ψ '' Set.range fun k : K => Z0.map (MulAut.conj k).toMonoidHom := by
    rintro B ⟨lam, rfl⟩
    obtain ⟨k, hk⟩ := hlam lam
    refine ⟨Z0.map (MulAut.conj k).toMonoidHom, ⟨k, rfl⟩, ?_⟩
    ext c
    rw [hψ]
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨w, hw, hwc⟩
      obtain ⟨x, hx⟩ := h0 hw
      have hxA : Multiplicative.toAdd x ∈ A := (hψ Z0 _).2 (by simpa using hx ▸ hw)
      have : z (Multiplicative.ofAdd (lam * Multiplicative.toAdd x)) =
          z (Multiplicative.ofAdd c) := by
        rw [← hk, ← hwc, ← hx]; rfl
      have h2 := Multiplicative.ofAdd.injective (hz this)
      refine AddSubgroup.mem_smul_pointwise_iff_exists _ _ _ |>.2 ⟨_, hxA, ?_⟩
      rw [Units.smul_def, smul_eq_mul, h2]
    · intro hc
      obtain ⟨s, hs, rfl⟩ := (AddSubgroup.mem_smul_pointwise_iff_exists _ _ _).1 hc
      refine ⟨z (Multiplicative.ofAdd s), (hψ Z0 s).1 hs, ?_⟩
      rw [hk, Units.smul_def, smul_eq_mul]
  have hfin : (Set.range fun k : K => Z0.map (MulAut.conj k).toMonoidHom).Finite :=
    Set.finite_range _
  have h1 : (MulAction.orbit Fˣ A : Set (AddSubgroup F)).ncard ≤
      (Set.range fun k : K => Z0.map (MulAut.conj k).toMonoidHom).ncard :=
    (Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)
  have h2 := card_le_card_orbit_units A hAtop
  rw [hAcard, Nat.card_coe_set_eq] at h2
  rw [Nat.card_coe_set_eq]
  exact h2.trans h1

end CFSG.Applications.LeanEval.FiveTransitive
