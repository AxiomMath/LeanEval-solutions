module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.LinkInputs
public import StacksFrontier.AlgebraicGeometry.GradedSectionRing.Commutativity
public import StacksFrontier.AlgebraicGeometry.AmpleLocalGeneration.FromExtension

set_option maxSynthPendingDepth 3

/-!
# The graded ring of sections of an ample line bundle (node `HT-3`, piece (b), step 2)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace KLOS.MordellWeil.Height.EmbedMult

universe u

attribute [local instance] Stacks.SheafOfModules.monoidalCategory
  Stacks.SheafOfModules.monoidalPreadditive Stacks.SheafOfModules.braidedCategory

variable {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

/-- The structure-sheaf-spelling of the category of `𝒪_X`-modules. -/
abbrev MC (X : Scheme.{u}) :=
  SheafOfModules.{u} (Stacks.SheafOfModules.TensorSheafification.structureSheaf X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X))

/-- `L^{⊗ n}` (graded-ring spelling). -/
abbrev TP (n : ℕ) : MC X :=
  Stacks.SheafOfModules.Invertible.tensorPower X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L (n : ℤ)

/-- Global sections of `L^{⊗ n}`, as morphisms out of the tensor unit. -/
abbrev Sec (n : ℕ) : Type _ := 𝟙_ (MC X) ⟶ TP L n

/-- The multiplication `Γ(L^a) × Γ(L^b) → Γ(L^{a+b})`. -/
abbrev smul {a b : ℕ} (s : Sec L a) (t : Sec L b) : Sec L (a + b) :=
  (Stacks.SheafOfModules.Invertible.tensorPowerSystem X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L).sectionMul s t

instance instGCommRing : DirectSum.GCommRing (fun n : ℕ => Sec L n) :=
  Stacks.SheafOfModules.Invertible.homGradedCommRingOfInvertible X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L

/-- The graded ring `⨁ₙ Γ(X, L^{⊗ n})`. -/
abbrev GR : Type _ := DirectSum ℕ (fun n : ℕ => Sec L n)

/-- The degree-`n` piece of `GR L`. -/
def piece (n : ℕ) : AddSubgroup (GR L) := (DirectSum.of (fun n : ℕ => Sec L n) n).range

theorem of_smul {a b : ℕ} (s : Sec L a) (t : Sec L b) :
    DirectSum.of (fun n : ℕ => Sec L n) (a + b) (smul L s t) =
      DirectSum.of (fun n : ℕ => Sec L n) a s * DirectSum.of (fun n : ℕ => Sec L n) b t := by
  rw [DirectSum.of_mul_of]
  rfl

theorem piece_mul_mem (i j : ℕ) (x y : GR L) (hx : x ∈ piece L i) (hy : y ∈ piece L j) :
    x * y ∈ piece L (i + j) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨smul L u v, (of_smul L u v)⟩

theorem of_mem_piece (n : ℕ) (t : Sec L n) :
    DirectSum.of (fun n : ℕ => Sec L n) n t ∈ piece L n := ⟨t, rfl⟩

/-- Pulling back `AddSubgroup.closure` of products along the injective `DirectSum.of`. -/
theorem of_mem_map_closure_iff {a b : ℕ} (t : Sec L (a + b)) :
    DirectSum.of (fun n : ℕ => Sec L n) (a + b) t ∈
        AddSubgroup.closure (Set.image2 (· * ·) (piece L a : Set (GR L)) (piece L b : Set (GR L))) ↔
      t ∈ AddSubgroup.closure {u : Sec L (a + b) | ∃ (s : Sec L a) (s' : Sec L b), u = smul L s s'} := by
  set φ := DirectSum.of (fun n : ℕ => Sec L n) (a + b) with hφ
  have hset : Set.image2 (· * ·) (piece L a : Set (GR L)) (piece L b : Set (GR L)) =
      φ '' {u : Sec L (a + b) | ∃ (s : Sec L a) (s' : Sec L b), u = smul L s s'} := by
    ext z
    constructor
    · rintro ⟨x, ⟨u, rfl⟩, y, ⟨v, rfl⟩, rfl⟩
      exact ⟨smul L u v, ⟨u, v, rfl⟩, of_smul L u v⟩
    · rintro ⟨w, ⟨u, v, rfl⟩, rfl⟩
      exact ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, (of_smul L u v).symm⟩
  rw [hset, ← AddMonoidHom.map_closure]
  constructor
  · intro h
    obtain ⟨w, hw, hwt⟩ := h
    have : w = t := DirectSum.of_injective (a + b) hwt
    exact this ▸ hw
  · intro h
    exact ⟨t, h, rfl⟩

end KLOS.MordellWeil.Height.EmbedMult

end
