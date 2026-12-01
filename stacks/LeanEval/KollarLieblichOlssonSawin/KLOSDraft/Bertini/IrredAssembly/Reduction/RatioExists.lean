module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Pencil
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.VanishAt
public import StacksFrontier.AlgebraicGeometry.AmpleTheory.Basic
public import StacksFrontier.AlgebraicGeometry.NonvanishingOpen.Basic

set_option maxSynthPendingDepth 3

/-!
# Every section has a ratio against a section nonvanishing at the generic point
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample

universe u

namespace KLOS.Bertini.Red

variable {X : Scheme.{u}} {L : X.Modules} [IsInvertibleModule X L]

/-- If `σ` does not vanish at the generic point, then every global section `σ'` is a multiple
`g • σ` on a neighbourhood of the generic point (`σ` trivializes `L` on its nonvanishing open). -/
theorem exists_isRatio [IsIntegral X] {σ : Γ(L, ⊤)} (hσ : genericPoint X ∉ zeroLocus L σ)
    (σ' : Γ(L, ⊤)) : ∃ τ : X.functionField, Jouanolou.IsRatio (L := L) σ σ' τ := by
  have hη : genericPoint X ∈ nonvanishingLocus L σ := by
    by_contra h
    exact hσ ((mem_zeroLocus_iff_notMem σ _).2 h)
  obtain ⟨V, _, hηV, _, ⟨t⟩⟩ :=
    Stacks.AmpleTheory.exists_affineOpen_trivialization L (x := genericPoint X) (U := ⊤) trivial
  set a := Stacks.NonvanishingOpen.trivTop t σ with ha
  set r := Stacks.NonvanishingOpen.trivTop t σ' with hr
  have hunit := (Stacks.NonvanishingOpen.mem_nonvanishingLocus_iff_isUnit t σ hηV).mp hη
  have hηW : genericPoint X ∈ X.basicOpen a := (X.mem_basicOpen a _ hηV).mpr hunit
  have hWV : X.basicOpen a ≤ V := X.basicOpen_le a
  have hu := RingedSpace.isUnit_res_basicOpen X.toRingedSpace a
  obtain ⟨b, hb⟩ : ∃ b : Γ(X, X.basicOpen a),
      X.presheaf.map (homOfLE hWV).op a * b = 1 := hu.exists_right_inv
  refine ⟨X.presheaf.germ (X.basicOpen a) _ hηW (X.presheaf.map (homOfLE hWV).op r * b),
    X.basicOpen a, hηW, X.presheaf.map (homOfLE hWV).op r * b, ?_, rfl⟩
  have e1 : L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ = a • Stacks.NonvanishingOpen.basis t :=
    Stacks.NonvanishingOpen.eq_triv_smul_basis t _
  have e2 : L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ' = r • Stacks.NonvanishingOpen.basis t :=
    Stacks.NonvanishingOpen.eq_triv_smul_basis t _
  have c : ∀ m : Γ(L, ⊤), L.presheaf.map (homOfLE (le_top : X.basicOpen a ≤ ⊤)).op m =
      L.presheaf.map (homOfLE hWV).op (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op m) :=
    fun m => by
      rw [← ConcreteCategory.comp_apply, ← L.presheaf.map_comp]; rfl
  have ms : ∀ (x : Γ(X, V)) (m : Γ(L, V)), L.presheaf.map (homOfLE hWV).op (x • m) =
      X.presheaf.map (homOfLE hWV).op x • L.presheaf.map (homOfLE hWV).op m :=
    fun x m => PresheafOfModules.map_smul _ _ _ _
  rw [c, c, e1, e2, ms, ms, smul_smul, mul_assoc, mul_comm b, hb, mul_one]
