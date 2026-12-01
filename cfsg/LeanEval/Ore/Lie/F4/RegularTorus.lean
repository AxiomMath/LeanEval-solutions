module

public import CFSG.Blueprint.ChevalleyRootGroupsTriangular
public import CFSG.Blueprint.ChevalleyRootGroupsTorus

/-!
# Generic regular torus element for the Chevalley groups

For a Chevalley tag `τ` and a field `K`, with `B` a bound for root heights and `c` integers with
`∑ i, c i * cartan i j = 1` for all `j`, the torus element `h = ∏ torusElt i (s ^ c i)` acts on the
basis vector `e_b` by `s ^ weight b`.  It normalises `posUnipotent` and `negUnipotent`, and when
`s ^ k ≠ 1` for `1 ≤ k ≤ 2B` it has trivial centraliser in both.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable {τ : Tag} {K : Type*} [Field K]

private local instance instRingEnd (τ : Tag) (R : Type*) [CommRing R] :
    Ring (Module.End R (RootModule τ R)) :=
  Module.End.instRing

/-- Product of torus elements along a list. -/
@[expose] def torusProd (τ : Tag) (K : Type*) [Field K] (l : List (Fin τ.rank × Kˣ)) :
    (Module.End K (RootModule τ K))ˣ :=
  (l.map fun p => torusElt τ K p.1 p.2).prod

/-- Eigenvalue of `torusProd` on `e_b`. -/
@[expose] def torusChar (τ : Tag) (K : Type*) [Field K] (l : List (Fin τ.rank × Kˣ))
    (w : Fin τ.rank → ℤ) : K :=
  (l.map fun p => ((p.2 ^ (∑ j, τ.cartan p.1 j * w j) : Kˣ) : K)).prod

theorem torusProd_nil : torusProd τ K [] = 1 := by simp [torusProd]

theorem torusProd_cons (p : Fin τ.rank × Kˣ) (l : List (Fin τ.rank × Kˣ)) :
    torusProd τ K (p :: l) = torusElt τ K p.1 p.2 * torusProd τ K l := by
  simp [torusProd]

theorem torusProd_single (l : List (Fin τ.rank × Kˣ)) (b : Label τ) :
    (torusProd τ K l : Module.End K (RootModule τ K)) (Finsupp.single b 1) =
      torusChar τ K l b.latticeWeight • Finsupp.single b 1 := by
  induction l with
  | nil => simp [torusProd, torusChar]
  | cons p l ih =>
    have ih' : (torusProd τ K l : Module.End K (RootModule τ K)) (Finsupp.single b 1) =
      torusChar τ K l b.latticeWeight • Finsupp.single b 1 := ih
    have : torusProd τ K (p :: l) = torusElt τ K p.1 p.2 * torusProd τ K l := by
      simp [torusProd]
    rw [this, Units.val_mul, Module.End.mul_apply, ih', map_smul, torusElt_single_eq, smul_smul]
    simp only [torusChar, List.map_cons, List.prod_cons]
    rw [mul_comm]

theorem torusProd_apply (l : List (Fin τ.rank × Kˣ)) (x : RootModule τ K) (a : Label τ) :
    (torusProd τ K l : Module.End K (RootModule τ K)) x a =
      torusChar τ K l a.latticeWeight * x a := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add]
  | single b r =>
    have : (Finsupp.single b r : RootModule τ K) = r • Finsupp.single b 1 := by simp
    rw [this, map_smul, torusProd_single]
    by_cases hab : a = b
    · subst hab; simp [mul_comm]
    · simp [Finsupp.single_apply, hab]

theorem torusProd_conj (l : List (Fin τ.rank × Kˣ)) {α : Fin τ.rank → ℤ} (hα : IsRoot τ α)
    (c : K) :
    torusProd τ K l * pinnedX τ K α c * (torusProd τ K l)⁻¹ =
      pinnedX τ K α (torusChar τ K l α * c) := by
  induction l generalizing c with
  | nil => simp [torusProd, torusChar]
  | cons p l ih =>
    have : torusProd τ K (p :: l) = torusElt τ K p.1 p.2 * torusProd τ K l := by
      simp [torusProd]
    rw [this, mul_inv_rev]
    calc torusElt τ K p.1 p.2 * torusProd τ K l * pinnedX τ K α c *
          ((torusProd τ K l)⁻¹ * (torusElt τ K p.1 p.2)⁻¹)
        = torusElt τ K p.1 p.2 * (torusProd τ K l * pinnedX τ K α c * (torusProd τ K l)⁻¹) *
          (torusElt τ K p.1 p.2)⁻¹ := by group
      _ = _ := by
        rw [ih, root_torus_conjugation p.1 hα]
        have e : torusChar τ K (p :: l) α =
            ((p.2 ^ (∑ j, τ.cartan p.1 j * α j) : Kˣ) : K) * torusChar τ K l α := by
          simp [torusChar]
        rw [e, mul_assoc]

end CFSG.LeanEval.Ore.Chev
