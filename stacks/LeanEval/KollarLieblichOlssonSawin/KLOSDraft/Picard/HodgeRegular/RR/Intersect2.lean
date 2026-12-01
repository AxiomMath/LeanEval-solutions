module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Intersect2
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.SurfaceEulerCharacteristic
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Additivity
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.AsymptoticRiemannRoch

set_option maxSynthPendingDepth 3

/-!
# Algebra of `intersect2`: the formula through Euler characteristics, symmetry, bilinearity
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.HodgeRR

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]

/-- Euler characteristic of an invertible sheaf. -/
def chiInv (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] : ℤ :=
  @eulerCharacteristic k _ X f _ M (SheafOfModules.isCoherent_of_isInvertible k f M)

theorem chiInv_congr {M N : X.Modules} [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] (e : M ≅ N) :
    chiInv f M = chiInv f N := by
  have := SheafOfModules.isCoherent_of_isInvertible k f M
  have := SheafOfModules.isCoherent_of_isInvertible k f N
  exact eulerCharacteristic_eq_of_iso k f e

/-- `χ(𝒪_X)` (with `𝒪_X` as an invertible sheaf). -/
abbrev unitMod (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem chiInv_unit_eq : chiInv f (unitMod X) =
    @eulerCharacteristic k _ X f _ (SheafOfModules.unit X.ringCatSheaf)
      (Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k f) := rfl

instance isInvertible_vec2 (A B : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 B] :
    ∀ j : Fin 2, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (![A, B] j) :=
  fun j => by fin_cases j <;> assumption

attribute [local instance] AlgebraicGeometry.isInvertible_update

section
variable (hd : topologicalKrullDim X ≤ 2) (L₁ L₂ : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₁]
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₂]

theorem intersect2_eq_chi :
    KLOS.intersect2 f hd L₁ L₂ =
      chiInv f (L₁.tensorObj L₂) - chiInv f L₁ - chiInv f L₂ + chiInv f (unitMod X) := by
  unfold KLOS.intersect2
  exact intersectionNumber_two_eq_eulerCharacteristic k f hd ![L₁, L₂]

theorem intersect2_comm' : KLOS.intersect2 f hd L₁ L₂ = KLOS.intersect2 f hd L₂ L₁ := by
  rw [intersect2_eq_chi, intersect2_eq_chi]
  have : chiInv f (L₁.tensorObj L₂) = chiInv f (L₂.tensorObj L₁) :=
    chiInv_congr f (Stacks.SheafOfModules.Invertible.tensorProductBraiding _ _ L₁ L₂)
  rw [this]; ring


theorem intersectionNumber_family_congr {L L' : Fin 2 → X.Modules}
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)]
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L' j)] (h : L = L') :
    intersectionNumber k f (𝟙 X) 2 hd L = intersectionNumber k f (𝟙 X) 2 hd L' := by
  subst h; rfl

theorem intersect2_eq_intersectionNumber :
    KLOS.intersect2 f hd L₁ L₂ = intersectionNumber k f (𝟙 X) 2 hd ![L₁, L₂] := rfl

/-- Additivity in the first slot. -/
theorem intersect2_tensor_left (A B : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 B] :
    KLOS.intersect2 f hd (A.tensorObj B) L₂ =
      KLOS.intersect2 f hd A L₂ + KLOS.intersect2 f hd B L₂ := by
  have h := intersectionNumber_update_tensor k f (𝟙 X) 2 hd 0 ![A.tensorObj B, L₂] A B
    (Iso.refl (A.tensorObj B))
  have e1 : Function.update ![A.tensorObj B, L₂] 0 A = ![A, L₂] := by
    funext j; fin_cases j
    · exact Function.update_self ..
    · exact Function.update_of_ne (by decide) ..
  have e2 : Function.update ![A.tensorObj B, L₂] 0 B = ![B, L₂] := by
    funext j; fin_cases j
    · exact Function.update_self ..
    · exact Function.update_of_ne (by decide) ..
  have h1 : intersectionNumber k f (𝟙 X) 2 hd (Function.update ![A.tensorObj B, L₂] 0 A) =
      intersectionNumber k f (𝟙 X) 2 hd ![A, L₂] := intersectionNumber_family_congr f hd e1
  have h2 : intersectionNumber k f (𝟙 X) 2 hd (Function.update ![A.tensorObj B, L₂] 0 B) =
      intersectionNumber k f (𝟙 X) 2 hd ![B, L₂] := intersectionNumber_family_congr f hd e2
  rw [h1, h2] at h
  exact h

theorem intersect2_tensor_right (A B : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 B] :
    KLOS.intersect2 f hd L₁ (A.tensorObj B) =
      KLOS.intersect2 f hd L₁ A + KLOS.intersect2 f hd L₁ B := by
  rw [intersect2_comm', intersect2_tensor_left, intersect2_comm' f hd A, intersect2_comm' f hd B]

theorem intersect2_congr_left {A B : X.Modules}
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 B] (e : A ≅ B) :
    KLOS.intersect2 f hd A L₂ = KLOS.intersect2 f hd B L₂ := by
  rw [intersect2_eq_chi, intersect2_eq_chi]
  rw [chiInv_congr f e]
  have e' : A.tensorObj L₂ ≅ B.tensorObj L₂ :=
    Stacks.SheafOfModules.Invertible.tensorProductIso _ _ e (Iso.refl L₂)
  rw [chiInv_congr f e']

theorem intersect2_congr_right {A B : X.Modules}
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 B] (e : A ≅ B) :
    KLOS.intersect2 f hd L₁ A = KLOS.intersect2 f hd L₁ B := by
  rw [intersect2_comm', intersect2_congr_left f hd L₁ e, intersect2_comm']

theorem intersect2_unit_left : KLOS.intersect2 f hd (unitMod X) L₂ = 0 := by
  rw [intersect2_eq_chi]
  have : chiInv f ((unitMod X).tensorObj L₂) = chiInv f L₂ :=
    chiInv_congr f (Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor _ _ L₂)
  rw [this]; ring


end

/-- Integer tensor power of an invertible sheaf. -/
abbrev tpow (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (n : ℤ) :
    X.Modules :=
  Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L n

example (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (n : ℤ) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tpow L n) := inferInstance

section
variable (hd : topologicalKrullDim X ≤ 2) (L₁ L₂ : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₁]
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₂]

theorem intersect2_tpow_succ (n : ℤ) :
    KLOS.intersect2 f hd (tpow L₁ (n + 1)) L₂ =
      KLOS.intersect2 f hd (tpow L₁ n) L₂ + KLOS.intersect2 f hd L₁ L₂ := by
  have e : tpow L₁ (n + 1) ≅ (tpow L₁ n).tensorObj L₁ :=
    (Stacks.SheafOfModules.Invertible.tensorPowerSuccIso X.presheaf X.ringCatSheaf.2 L₁ n).symm
  rw [intersect2_congr_left f hd L₂ e, intersect2_tensor_left]

/-- `(L^n · M) = n (L · M)` for all `n : ℤ`. -/
theorem intersect2_tpow_left (n : ℤ) :
    KLOS.intersect2 f hd (tpow L₁ n) L₂ = n * KLOS.intersect2 f hd L₁ L₂ := by
  induction n using Int.induction_on with
  | zero =>
    have e : tpow L₁ 0 ≅ unitMod X := Iso.refl _
    rw [intersect2_congr_left f hd L₂ e, intersect2_unit_left]; simp
  | succ i ih => rw [intersect2_tpow_succ, ih]; push_cast; ring
  | pred i ih =>
    have := intersect2_tpow_succ f hd L₁ L₂ (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) from by ring, ih] at this
    linarith

theorem intersect2_tpow_right (n : ℤ) :
    KLOS.intersect2 f hd L₁ (tpow L₂ n) = n * KLOS.intersect2 f hd L₁ L₂ := by
  rw [intersect2_comm', intersect2_tpow_left, intersect2_comm' f hd L₂]

end

end KLOS.HodgeRR
end
