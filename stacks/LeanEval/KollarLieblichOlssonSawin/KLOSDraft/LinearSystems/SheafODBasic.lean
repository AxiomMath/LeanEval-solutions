module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCodimensionOne

set_option maxSynthPendingDepth 3

/-!
# Order-of-vanishing preliminaries for `𝒪(D)`

* `Scheme.ord_add_ge` : `min (ord f x) (ord g x) ≤ ord (f + g) x` on a normal scheme;
* `Scheme.exists_germ_eq_of_forall_zero_le_ord` : algebraic Hartogs on an open `U`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

theorem ord_add_ge {x : X} {f g : X.functionField} (hfg : f + g ≠ 0) :
    min (ord f x) (ord g x) ≤ ord (f + g) x := by
  by_cases hx : coheight x = 1
  · have := Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk hx
    exact ord_add hfg
  · simp [hx]

theorem germToFunctionField_res {A B : X.Opens} [Nonempty A] [Nonempty B] (h : A ≤ B)
    (s : Γ(X, B)) :
    X.germToFunctionField A (X.presheaf.map (homOfLE h).op s) = X.germToFunctionField B s :=
  X.presheaf.germ_res_apply (homOfLE h) _ _ s

/-- Algebraic Hartogs on an open set. -/
theorem exists_germ_eq_of_forall_zero_le_ord (U : X.Opens) [Nonempty U] {z : X.functionField}
    (hz : z ≠ 0) (h : ∀ y : X, coheight y = 1 → y ∈ U → 0 ≤ ord z y) :
    ∃ a : Γ(X, U), X.germToFunctionField U a = z := by
  classical
  have hgen (W : X.Opens) (hW : Nonempty W) : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using hW)
  have hloc : ∀ x : U, z ∈ (algebraMap (X.presheaf.stalk x.1) X.functionField).range := fun x =>
    mem_range_algebraMap_stalk_of_forall_coheight_eq_one x.1 fun y hy hyx =>
      (mem_range_algebraMap_stalk_iff_zero_le_ord hy hz).mpr
        (h y hy (hyx.mem_open U.isOpen x.2))
  choose c hc using hloc
  choose V hxV r hr using fun x : U => X.presheaf.germ_exist (x := x.1) (c x)
  let W : U → X.Opens := fun x => V x ⊓ U
  have hxW : ∀ x : U, x.1 ∈ W x := fun x => ⟨hxV x, x.2⟩
  let r' : ∀ x : U, Γ(X, W x) := fun x => X.presheaf.map (homOfLE inf_le_left).op (r x)
  have hne (x : U) : Nonempty (W x) := ⟨⟨x.1, hxW x⟩⟩
  have hs : ∀ x : U, X.germToFunctionField (W x) (r' x) = z := fun x => by
    have := hne x
    have : Nonempty (V x) := ⟨⟨x.1, hxV x⟩⟩
    simp only [r']
    rw [germToFunctionField_res, ← Scheme.algebraMap_germ_eq_germToFunctionField X (hxV x),
      hr x, hc x]
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf W r' := by
    intro x y
    have : Nonempty (W x ⊓ W y : X.Opens) :=
      ⟨⟨genericPoint X, hgen _ (hne x), hgen _ (hne y)⟩⟩
    have := hne x
    have := hne y
    apply X.germToFunctionField_injective (W x ⊓ W y : X.Opens)
    exact (germToFunctionField_res (A := W x ⊓ W y) (B := W x) inf_le_left (r' x)).trans
      ((hs x).trans ((hs y).symm.trans
        (germToFunctionField_res (A := W x ⊓ W y) (B := W y) inf_le_right (r' y)).symm))
  obtain ⟨t, ht, -⟩ :=
    X.sheaf.existsUnique_gluing' W U (fun x => homOfLE inf_le_right)
      (fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) r' hcompat
  refine ⟨t, ?_⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  have hres : X.presheaf.map (homOfLE (inf_le_right : W x ≤ U)).op t = r' x := ht x
  rw [← X.presheaf.germ_res_apply (homOfLE (inf_le_right : W x ≤ U)) (genericPoint X)
    (hgen _ (hne x)) t, hres]
  exact hs x

end AlgebraicGeometry.Scheme

end
