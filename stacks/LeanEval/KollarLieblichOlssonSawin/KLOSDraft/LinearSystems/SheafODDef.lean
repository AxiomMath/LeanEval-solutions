module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODBasic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

set_option maxSynthPendingDepth 3

/-!
# The sheaf `𝒪(D)` as a subsheaf of the constant sheaf `K(X)`

For a Weil divisor `D` on a normal integral locally noetherian scheme `X`,
`𝒪(D)(U) = {g ∈ K(X) | g = 0 ∨ (U ≠ ∅ ∧ ∀ codim-one points Z ∈ U, ord_Z g + D_Z ≥ 0)}`,
with restriction maps the inclusions.  This file builds it as an `X.Modules`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Opposite

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- Membership of `g ∈ K(X)` in `𝒪(D)(U)`. -/
def ODCond (D : Div X) (U : X.Opens) (g : X.functionField) : Prop :=
  g = 0 ∨ ((U : Set X).Nonempty ∧ ∀ Z : CodimOne X, Z.1 ∈ U → 0 ≤ X.ord g Z.1 + D Z)

theorem ODCond.nonempty {D : Div X} {U : X.Opens} {g : X.functionField} (h : ODCond D U g)
    (hg : g ≠ 0) : (U : Set X).Nonempty :=
  h.resolve_left hg |>.1

theorem ODCond.mono {D : Div X} {U V : X.Opens} (hVU : V ≤ U) (hV : (V : Set X).Nonempty)
    {g : X.functionField} (h : ODCond D U g) : ODCond D V g := by
  rcases h with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hV, fun Z hZ => h Z (hVU hZ)⟩

theorem ord_neg' (g : X.functionField) (x : X) : X.ord (-g) x = X.ord g x := by
  by_cases hg : g = 0
  · simp [hg]
  have h1 : X.ord (-1 : X.functionField) x = 0 := by
    have := Scheme.ord_mul (x := x) (f := (-1 : X.functionField)) (g := -1) (by simp) (by simp)
    have h1' : X.ord (1 : X.functionField) x = 0 := by
      by_cases hx : coheight x = 1
      · simp [Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
      · simp [hx]
    simp only [neg_mul_neg, mul_one, h1'] at this
    omega
  have := Scheme.ord_mul (x := x) (f := (-1 : X.functionField)) (g := g) (by simp) hg
  simpa [h1] using this

theorem ODCond.neg {D : Div X} {U : X.Opens} {g : X.functionField} (h : ODCond D U g) :
    ODCond D U (-g) := by
  rcases h with h | ⟨hU, h⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨hU, fun Z hZ => by rw [ord_neg']; exact h Z hZ⟩

theorem ODCond.add {D : Div X} {U : X.Opens} {g h : X.functionField} (hg : ODCond D U g)
    (hh : ODCond D U h) : ODCond D U (g + h) := by
  by_cases hgh : g + h = 0
  · exact Or.inl hgh
  by_cases hg0 : g = 0
  · simpa [hg0] using hh
  by_cases hh0 : h = 0
  · simpa [hh0] using hg
  obtain ⟨hU, hg'⟩ := hg.resolve_left hg0
  obtain ⟨-, hh'⟩ := hh.resolve_left hh0
  refine Or.inr ⟨hU, fun Z hZ => ?_⟩
  have := Scheme.ord_add_ge (x := Z.1) hgh
  have h1 := hg' Z hZ
  have h2 := hh' Z hZ
  rw [min_def] at this
  split_ifs at this <;> omega

variable (D : Div X)

/-- `𝒪(D)(U)` as a subgroup of `K(X)`. -/
def odGroup (U : X.Opens) : AddSubgroup X.functionField where
  carrier := {g | ODCond D U g}
  zero_mem' := Or.inl rfl
  add_mem' := ODCond.add
  neg_mem' := ODCond.neg

open Classical in
/-- The image in `K(X)` of a section of `𝒪_X` over `U` (junk value `0` for empty `U`). -/
def odGerm (U : X.Opens) (a : Γ(X, U)) : X.functionField :=
  if h : Nonempty U then X.germToFunctionField U a else 0

theorem odGerm_of_nonempty (U : X.Opens) [h : Nonempty U] (a : Γ(X, U)) :
    odGerm U a = X.germToFunctionField U a := by unfold odGerm; exact dif_pos h

theorem odGerm_of_isEmpty (U : X.Opens) (h : ¬ Nonempty U) (a : Γ(X, U)) : odGerm U a = 0 := by
  unfold odGerm; exact dif_neg h

theorem ODCond.smul {D : Div X} {U : X.Opens} {g : X.functionField} (a : Γ(X, U))
    (h : ODCond D U g) : ODCond D U (odGerm U a * g) := by
  by_cases hg : g = 0
  · exact Or.inl (by simp [hg])
  have hU : Nonempty U := by
    obtain ⟨x, hx⟩ := h.nonempty hg
    exact ⟨⟨x, hx⟩⟩
  rw [odGerm_of_nonempty]
  by_cases ha : a = 0
  · exact Or.inl (by simp [ha])
  refine Or.inr ⟨h.nonempty hg, fun Z hZ => ?_⟩
  have h1 := Scheme.ord_le_smul (x := Z.1) hZ ha g
  have h2 := (h.resolve_left hg).2 Z hZ
  have : a • g = X.germToFunctionField U a * g := by
    rw [Algebra.smul_def]; rfl
  rw [this] at h1
  omega

theorem odGerm_mul (U : X.Opens) (a b : Γ(X, U)) :
    odGerm U (a * b) = odGerm U a * odGerm U b := by
  by_cases h : Nonempty U
  · simp [odGerm_of_nonempty]
  · simp [odGerm_of_isEmpty U h]

theorem odGerm_add (U : X.Opens) (a b : Γ(X, U)) :
    odGerm U (a + b) = odGerm U a + odGerm U b := by
  by_cases h : Nonempty U
  · simp [odGerm_of_nonempty]
  · simp [odGerm_of_isEmpty U h]

theorem odGerm_zero (U : X.Opens) : odGerm U 0 = 0 := by
  by_cases h : Nonempty U
  · simp [odGerm_of_nonempty]
  · simp [odGerm_of_isEmpty U h]

theorem odGroup_eq_zero_of_isEmpty {U : X.Opens} (h : ¬ Nonempty U) (g : odGroup D U) :
    g.1 = 0 := by
  by_contra hg
  obtain ⟨x, hx⟩ := ODCond.nonempty g.2 hg
  exact h ⟨⟨x, hx⟩⟩

instance (U : X.Opens) : SMul Γ(X, U) (odGroup D U) :=
  ⟨fun a g => ⟨odGerm U a * g.1, ODCond.smul a g.2⟩⟩

theorem odSMul_val (U : X.Opens) (a : Γ(X, U)) (g : odGroup D U) :
    (a • g).1 = odGerm U a * g.1 := rfl

instance odModule (U : X.Opens) : Module Γ(X, U) (odGroup D U) where
  one_smul g := by
    apply Subtype.ext
    rw [odSMul_val]
    by_cases h : Nonempty U
    · rw [odGerm_of_nonempty]; simp
    · rw [odGroup_eq_zero_of_isEmpty D h g]; simp
  mul_smul a b g := by
    apply Subtype.ext
    simp only [odSMul_val, odGerm_mul, mul_assoc]
  smul_zero a := by
    apply Subtype.ext
    simp [odSMul_val]
  smul_add a g h := by
    apply Subtype.ext
    simp [odSMul_val, mul_add]
  add_smul a b g := by
    apply Subtype.ext
    simp [odSMul_val, odGerm_add, add_mul]
  zero_smul g := by
    apply Subtype.ext
    simp [odSMul_val, odGerm_zero]

end KLOS

end
