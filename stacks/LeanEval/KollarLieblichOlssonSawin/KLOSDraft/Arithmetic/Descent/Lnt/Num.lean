module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.Curve
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm

set_option maxSynthPendingDepth 3

/-!
# The numerical Picard group of a regular proper surface

For `Y` an integral regular proper surface over a field `k` we put `Pic(Y)` for
`Stacks.SheafOfModules.PicardGroup Y.presheaf Y.ringCatIsSheaf`, and
* `picForm` the intersection form on `Pic(Y)` (from `AlgebraicGeometry.picardIntersection`),
* `numTrivSubgroup` its radical (numerically trivial classes),
* `NumGroup` the quotient, with the descended form `numForm`, which is nondegenerate, and
  `NumGroup` is torsion free.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Descent.Lnt

variable {Y : Scheme.{u}} {k : Type u} [Field k]

/-- `Pic(Y)`. -/
abbrev Pic (Y : Scheme.{u}) : Type (u + 1) :=
  Stacks.SheafOfModules.PicardGroup Y.presheaf Y.ringCatIsSheaf

section
variable (f : Y ⟶ Spec (.of k)) [IsProper f] (hd : topologicalKrullDim Y ≤ 2)

/-- The intersection pairing of two classes in `Pic(Y)`. -/
def pic2 (x y : Pic Y) : ℤ := picardIntersection k f (𝟙 Y) 2 hd ![x, y]

theorem pic2_add_left (a b y : Pic Y) : pic2 f hd (a + b) y = pic2 f hd a y + pic2 f hd b y := by
  have h := (picardIntersection k f (𝟙 Y) 2 hd).map_update_add ![a, y] 0 a b
  have e : ∀ c : Pic Y, Function.update (![a, y] : Fin 2 → Pic Y) 0 c = ![c, y] := fun c => by
    ext j; fin_cases j <;> simp
  rw [e, e, e] at h
  exact h

theorem pic2_add_right (x a b : Pic Y) : pic2 f hd x (a + b) = pic2 f hd x a + pic2 f hd x b := by
  have h := (picardIntersection k f (𝟙 Y) 2 hd).map_update_add ![x, a] 1 a b
  have e : ∀ c : Pic Y, Function.update (![x, a] : Fin 2 → Pic Y) 1 c = ![x, c] := fun c => by
    ext j; fin_cases j <;> simp
  rw [e, e, e] at h
  exact h

theorem pic2_eq_intersect2_rep (x y : Pic Y) :
    pic2 f hd x y =
      KLOS.intersect2 f hd (AlgebraicGeometry.picardRep x) (AlgebraicGeometry.picardRep y) := by
  have e : (fun q : Fin 2 => AlgebraicGeometry.picardRep (![x, y] q)) =
      ![AlgebraicGeometry.picardRep x, AlgebraicGeometry.picardRep y] := by
    ext j; fin_cases j <;> rfl
  rw [pic2, picardIntersection_apply, HodgeRR.intersect2_eq_intersectionNumber]
  exact HodgeRR.intersectionNumber_family_congr f hd e

theorem pic2_comm (x y : Pic Y) : pic2 f hd x y = pic2 f hd y x := by
  rw [pic2_eq_intersect2_rep, pic2_eq_intersect2_rep]
  exact KLOS.intersect2_comm f hd _ _

theorem pic2_class (L M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] :
    pic2 f hd (Stacks.SheafOfModules.picardClass Y.presheaf Y.ringCatIsSheaf L inferInstance)
      (Stacks.SheafOfModules.picardClass Y.presheaf Y.ringCatIsSheaf M inferInstance) =
    KLOS.intersect2 f hd L M := by
  have h := picardIntersection_picardClass k f (𝟙 Y) 2 hd ![L, M]
  have e : (fun q : Fin 2 => Stacks.SheafOfModules.picardClass Y.presheaf Y.ringCatIsSheaf
      (![L, M] q) inferInstance) =
      ![Stacks.SheafOfModules.picardClass Y.presheaf Y.ringCatIsSheaf L inferInstance,
        Stacks.SheafOfModules.picardClass Y.presheaf Y.ringCatIsSheaf M inferInstance] := by
    ext j; fin_cases j <;> rfl
  rw [e] at h
  exact h

/-- The intersection form on `Pic(Y)`. -/
def picForm : Pic Y →+ Pic Y →+ ℤ :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => pic2 f hd x y) (pic2_add_right f hd x))
    (fun a b => by ext y; exact pic2_add_left f hd a b y)

@[simp] theorem picForm_apply (x y : Pic Y) : picForm f hd x y = pic2 f hd x y := rfl

end

section
variable (f : Y ⟶ Spec (.of k)) [IsProper f] (hdim : topologicalKrullDim Y = 2)

/-- The numerically trivial classes in `Pic(Y)`: the radical of the intersection form. -/
def numTrivSubgroup : AddSubgroup (Pic Y) := (picForm f hdim.le).ker

theorem mem_numTrivSubgroup {x : Pic Y} :
    x ∈ numTrivSubgroup f hdim ↔ ∀ y, pic2 f hdim.le x y = 0 := by
  simp [numTrivSubgroup, AddMonoidHom.mem_ker, DFunLike.ext_iff]

/-- The numerical Picard group `Pic(Y) / ≡`. -/
abbrev NumGroup : Type (u + 1) := Pic Y ⧸ numTrivSubgroup f hdim

/-- The descended intersection form on `NumGroup`. -/
def numForm : NumGroup f hdim →+ NumGroup f hdim →+ ℤ :=
  QuotientAddGroup.lift (numTrivSubgroup f hdim)
    (AddMonoidHom.mk'
      (fun x => QuotientAddGroup.lift (numTrivSubgroup f hdim) (picForm f hdim.le x) (by
        intro y hy
        have := (mem_numTrivSubgroup f hdim).1 hy x
        simpa [pic2_comm f hdim.le x y] using this))
      (fun a b => by
        ext y
        simp [pic2_add_left]))
    (by
      intro x hx
      ext y
      simp [(mem_numTrivSubgroup f hdim).1 hx y])

theorem numForm_mk (x y : Pic Y) :
    numForm f hdim (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) = pic2 f hdim.le x y := rfl

theorem numForm_class (L M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] :
    numForm f hdim
      (QuotientAddGroup.mk
        (Stacks.SheafOfModules.picardClass Y.presheaf Y.ringCatIsSheaf L inferInstance))
      (QuotientAddGroup.mk
        (Stacks.SheafOfModules.picardClass Y.presheaf Y.ringCatIsSheaf M inferInstance)) =
    KLOS.intersect2 f hdim.le L M := pic2_class f hdim.le L M

theorem numForm_comm (x y : NumGroup f hdim) : numForm f hdim x y = numForm f hdim y x := by
  induction x using QuotientAddGroup.induction_on
  induction y using QuotientAddGroup.induction_on
  exact pic2_comm f hdim.le _ _

/-- Nondegeneracy of the descended form. -/
theorem numForm_nondegenerate {x : NumGroup f hdim} (h : ∀ y, numForm f hdim x y = 0) :
    x = 0 := by
  induction x using QuotientAddGroup.induction_on with | _ x
  have : (QuotientAddGroup.mk x : NumGroup f hdim) = 0 :=
    (QuotientAddGroup.eq_zero_iff x).2
      ((mem_numTrivSubgroup f hdim).2 fun y => h (QuotientAddGroup.mk y))
  exact this

/-- `NumGroup` is torsion free. -/
instance : NoZeroSMulDivisors ℤ (NumGroup f hdim) where
  eq_zero_or_eq_zero_of_smul_eq_zero {n x} h := by
    rcases eq_or_ne n 0 with hn | hn
    · exact Or.inl hn
    · refine Or.inr (numForm_nondegenerate f hdim fun y => ?_)
      have := congrArg (fun z => numForm f hdim z y) h
      simp at this
      tauto

/-- A numerically trivial class has degree zero on every curve (so the radical is contained in
the `IsNumTrivial` classes). -/
theorem isNumTrivial_of_mem [IsIntegral Y] (hreg : AlgebraicGeometry.IsRegular Y)
    (L : Y.Modules) [hL : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (h : Stacks.SheafOfModules.picardClass Y.presheaf Y.ringCatIsSheaf L hL ∈
      numTrivSubgroup f hdim) :
    KLOS.IsNumTrivial f L := by
  intro z hz
  obtain ⟨E, hE, hEq⟩ := HodgeRR.cycleDegree_eq_intersect2 f hreg hdim L hz
  rw [hEq, ← pic2_class f hdim.le L E]
  exact (mem_numTrivSubgroup f hdim).1 h _

end

end KLOS.Descent.Lnt
end
