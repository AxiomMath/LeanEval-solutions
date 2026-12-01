module

public import Mathlib.GroupTheory.Schreier
public import Mathlib.Tactic.Group

@[expose] public section

/-!
# Schreier cocycles for finite coset calculations

This file packages the part of the Reidemeister--Schreier argument which is
independent of a particular finite coset action.  A chosen system of orbit
representatives gives a cocycle with values in the stabilizer.  Its values on
a generating set generate every commutative image of that stabilizer.
-/

namespace Submission.Section7SchreierCocycle

open Group

universe u v w

noncomputable section

variable {G : Type u} [Group G]
variable {X : Type v} [MulAction G X] [MulAction.IsPretransitive G X]

/-- A representative carrying the chosen base point to `a`, normalized to
be the identity at the base point. -/
noncomputable def orbitRepresentative (o a : X) : G := by
  classical
  exact if h : a = o then 1 else
    Classical.choose (MulAction.IsPretransitive.exists_smul_eq o a)

@[simp] theorem orbitRepresentative_self (o : X) :
    orbitRepresentative (G := G) o o = 1 := by
  simp [orbitRepresentative]

theorem orbitRepresentative_smul (o a : X) :
    orbitRepresentative (G := G) o a • o = a := by
  by_cases h : a = o
  · subst a
    simp
  · simp only [orbitRepresentative, h, ↓reduceDIte]
    exact Classical.choose_spec
      (MulAction.IsPretransitive.exists_smul_eq o a)

/-- The Schreier cocycle associated to the normalized orbit representatives.
It takes values in the stabilizer of the base point. -/
noncomputable def schreierCocycle (o : X) (g : G) (a : X) :
    MulAction.stabilizer G o :=
  ⟨(orbitRepresentative (G := G) o (g • a))⁻¹ * g *
      orbitRepresentative (G := G) o a, by
    rw [MulAction.mem_stabilizer_iff]
    calc
      ((orbitRepresentative (G := G) o (g • a))⁻¹ * g *
          orbitRepresentative (G := G) o a) • o =
          (orbitRepresentative (G := G) o (g • a))⁻¹ •
            (g • (orbitRepresentative (G := G) o a • o)) := by
              simp only [mul_smul]
      _ = (orbitRepresentative (G := G) o (g • a))⁻¹ •
          (g • a) := by rw [orbitRepresentative_smul]
      _ = (orbitRepresentative (G := G) o (g • a))⁻¹ •
          (orbitRepresentative (G := G) o (g • a) • o) := by
            rw [orbitRepresentative_smul]
      _ = o := inv_smul_smul _ _⟩

@[simp] theorem schreierCocycle_one (o a : X) :
    schreierCocycle (G := G) o 1 a = 1 := by
  apply Subtype.ext
  simp [schreierCocycle]

theorem schreierCocycle_mul (o : X) (g h : G) (a : X) :
    schreierCocycle o (g * h) a =
      schreierCocycle o g (h • a) * schreierCocycle o h a := by
  apply Subtype.ext
  simp only [schreierCocycle, Subgroup.coe_mul, mul_smul]
  group

theorem schreierCocycle_inv (o : X) (g : G) (a : X) :
    schreierCocycle o g⁻¹ a =
      (schreierCocycle o g (g⁻¹ • a))⁻¹ := by
  have hprod :
      schreierCocycle o g (g⁻¹ • a) *
        schreierCocycle o g⁻¹ a = 1 := by
    rw [← schreierCocycle_mul]
    simp
  calc
    schreierCocycle o g⁻¹ a =
        (schreierCocycle o g (g⁻¹ • a))⁻¹ *
          (schreierCocycle o g (g⁻¹ • a) *
            schreierCocycle o g⁻¹ a) := by group
    _ = (schreierCocycle o g (g⁻¹ • a))⁻¹ := by rw [hprod]; simp

@[simp] theorem schreierCocycle_stabilizer (o : X)
    (h : MulAction.stabilizer G o) :
    schreierCocycle o (h : G) o = h := by
  apply Subtype.ext
  have hfix : (h : G) • o = o :=
    MulAction.mem_stabilizer_iff.mp h.property
  simp [schreierCocycle, hfix]

/-- Values of the Schreier cocycle on a generating set generate the image of
the whole stabilizer under any homomorphism to a commutative group.  The
commutativity assumption is used only to make the cocycle condition stable
under inverses inside the generated subgroup. -/
theorem range_le_closure_schreierCocycle_generators
    {A : Type w} [CommGroup A] (o : X) (S : Set G)
    (hS : Subgroup.closure S = ⊤)
    (q : MulAction.stabilizer G o →* A) :
    MonoidHom.range q ≤ Subgroup.closure
      (Set.range fun p : {g : G // g ∈ S} × X =>
        q (schreierCocycle o p.1.1 p.2)) := by
  let K : Subgroup A := Subgroup.closure
    (Set.range fun p : {g : G // g ∈ S} × X =>
      q (schreierCocycle o p.1.1 p.2))
  let P : Subgroup G :=
    { carrier := {g | ∀ a : X, q (schreierCocycle o g a) ∈ K}
      one_mem' := by
        intro a
        simp
      mul_mem' := by
        intro g h hg hh a
        rw [schreierCocycle_mul, map_mul]
        exact K.mul_mem (hg (h • a)) (hh a)
      inv_mem' := by
        intro g hg a
        rw [schreierCocycle_inv, map_inv]
        exact K.inv_mem (hg (g⁻¹ • a)) }
  have hSP : S ⊆ P := by
    intro g hg
    change ∀ a : X, q (schreierCocycle o g a) ∈ K
    intro a
    exact Subgroup.subset_closure
      ⟨(⟨g, hg⟩, a), rfl⟩
  have hP : P = ⊤ := by
    apply top_unique
    rw [← hS]
    rw [Subgroup.closure_le]
    exact hSP
  intro y hy
  rcases hy with ⟨h, rfl⟩
  change q h ∈ K
  have hh : (h : G) ∈ P := by rw [hP]; exact Subgroup.mem_top _
  have hbase := hh o
  simpa using hbase

/-- Identify the stabilizer of the distinguished left coset with the
original subgroup. -/
noncomputable def quotientStabilizerEquiv (H : Subgroup G) :
    MulAction.stabilizer G (↑(1 : G) : G ⧸ H) ≃* H :=
  MulEquiv.subgroupCongr (MulAction.stabilizer_quotient H)

/-- The Schreier cocycle for the canonical action on the left cosets of a
subgroup, with its values transported back to that subgroup. -/
noncomputable def quotientSchreierCocycle (H : Subgroup G)
    (g : G) (a : G ⧸ H) : H :=
  quotientStabilizerEquiv H
    (schreierCocycle (↑(1 : G) : G ⧸ H) g a)

@[simp] theorem quotientSchreierCocycle_subgroup (H : Subgroup G)
    (h : H) :
    quotientSchreierCocycle H (h : G) (↑(1 : G) : G ⧸ H) = h := by
  have hfix : (h : G) • (↑(1 : G) : G ⧸ H) = ↑(1 : G) := by
    rw [← MulAction.mem_stabilizer_iff,
      MulAction.stabilizer_quotient]
    exact h.property
  apply Subtype.ext
  simp [quotientSchreierCocycle, quotientStabilizerEquiv,
    schreierCocycle, hfix]

/-- Coset Schreier generators generate every commutative image of `H`. -/
theorem range_le_closure_quotientSchreierCocycle_generators
    {A : Type w} [CommGroup A] (H : Subgroup G) (S : Set G)
    (hS : Subgroup.closure S = ⊤) (q : H →* A) :
    MonoidHom.range q ≤ Subgroup.closure
      (Set.range fun p : {g : G // g ∈ S} × (G ⧸ H) =>
        q (quotientSchreierCocycle H p.1.1 p.2)) := by
  let e := quotientStabilizerEquiv H
  let q' : MulAction.stabilizer G (↑(1 : G) : G ⧸ H) →* A :=
    q.comp e.toMonoidHom
  have hgen := range_le_closure_schreierCocycle_generators
    (G := G) (X := G ⧸ H) (↑(1 : G) : G ⧸ H) S hS q'
  intro y hy
  rcases hy with ⟨h, rfl⟩
  let h' : MulAction.stabilizer G (↑(1 : G) : G ⧸ H) := e.symm h
  have hh : q' h' ∈ MonoidHom.range q' := ⟨h', rfl⟩
  have := hgen hh
  have heh : e h' = h := e.apply_symm_apply h
  change q (e h') ∈ _ at this
  rw [heh] at this
  simpa [q', e, quotientSchreierCocycle] using this

end

end Submission.Section7SchreierCocycle
