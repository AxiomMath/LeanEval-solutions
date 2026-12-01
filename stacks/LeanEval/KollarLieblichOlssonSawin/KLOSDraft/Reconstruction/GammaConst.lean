module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.GammaStep

set_option maxSynthPendingDepth 3

/-!
# The degree-zero part of the section ring: `L(0) = κ` and `γ₀ = σ`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Function

universe u

namespace KLOS

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
  [IsLocallyNoetherian Y] [IsNormal X] [IsNormal Y]

section Const

variable (κ : Type u) [Field κ] [Algebra κ X.functionField] (hκ : IsConstantField X κ)

include hκ

theorem algebraMap_mem_L_zero (D : Div X) (c : κ) :
    algebraMap κ X.functionField c ∈ L κ (0 • D) := by
  rw [mem_L κ hκ]
  rcases (hκ _).2 ⟨c, rfl⟩ with h | h
  · right; simpa [zero_smul] using h
  · left; exact h

theorem exists_algebraMap_of_mem_L_zero (D : Div X) (x : L κ (0 • D)) :
    ∃ c : κ, algebraMap κ X.functionField c = (x : X.functionField) := by
  have := x.2
  rw [mem_L κ hκ] at this
  rcases this with h | h
  · exact ⟨0, by simp [h]⟩
  · exact (hκ _).1 (Or.inl (by simpa [zero_smul] using h))

omit hκ

end Const

variable (κX κY : Type u) [Field κX] [Algebra κX X.functionField] [Field κY]
  [Algebra κY Y.functionField] (hκX : IsConstantField X κX) (hκY : IsConstantField Y κY)

include hκX hκY

/-- `γ₀ = σ` on the constants `L(0) = κ`. -/
theorem exists_gamma_zero (D : Div X) (D' : Div Y) (σ : κX ≃+* κY) :
    ∃ g : L κX (0 • D) →ₛₗ[(σ : κX →+* κY)] L κY (0 • D'), Bijective g ∧
      ∀ (x : L κX (0 • D)) (c : κX), algebraMap κX X.functionField c = (x : X.functionField) →
        (g x : Y.functionField) = algebraMap κY Y.functionField (σ c) := by
  classical
  have hinjX := (algebraMap κX X.functionField).injective
  have hinjY := (algebraMap κY Y.functionField).injective
  let cst : L κX (0 • D) → κX := fun x => Classical.choose (exists_algebraMap_of_mem_L_zero κX hκX D x)
  have hcst : ∀ x, algebraMap κX X.functionField (cst x) = (x : X.functionField) := fun x =>
    Classical.choose_spec (exists_algebraMap_of_mem_L_zero κX hκX D x)
  have hcst' : ∀ (x : L κX (0 • D)) (c : κX), algebraMap κX X.functionField c = (x : X.functionField) → cst x = c :=
    fun x c h => hinjX ((hcst x).trans h.symm)
  let g : L κX (0 • D) →ₛₗ[(σ : κX →+* κY)] L κY (0 • D') :=
    { toFun := fun x => ⟨algebraMap κY Y.functionField (σ (cst x)),
        algebraMap_mem_L_zero κY hκY D' _⟩
      map_add' := fun x y => by
        apply Subtype.ext
        have : cst (x + y) = cst x + cst y := hcst' _ _ (by simp [hcst])
        simp [this]
      map_smul' := fun a x => by
        apply Subtype.ext
        have : cst (a • x) = a * cst x := hcst' _ _ (by simp [hcst, Algebra.smul_def])
        simp [this, Algebra.smul_def] }
  refine ⟨g, ⟨fun x y hxy => ?_, fun y => ?_⟩, fun x c h => ?_⟩
  · have h1 := congrArg Subtype.val hxy
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk] at h1
    have := σ.injective (hinjY h1)
    apply Subtype.ext
    rw [← hcst x, ← hcst y, this]
  · obtain ⟨d, hd⟩ := exists_algebraMap_of_mem_L_zero κY hκY D' y
    let x : L κX (0 • D) := ⟨algebraMap κX X.functionField (σ.symm d),
      algebraMap_mem_L_zero κX hκX D _⟩
    have : cst x = σ.symm d := hcst' x _ rfl
    refine ⟨x, Subtype.ext ?_⟩
    simp [g, this, hd]
  · have := hcst' x c h
    simp [g, this]

end KLOS

end
