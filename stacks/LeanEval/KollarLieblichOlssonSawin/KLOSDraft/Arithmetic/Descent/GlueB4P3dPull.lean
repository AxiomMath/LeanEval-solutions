module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3dTriv

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, P3d: pullback of a cocycle-trivialised module
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace KLOS.Descent.Glue

variable {Y : Scheme.{u}} {ι : Type u} {V : ι → Y.Opens}

namespace CocycleTriv

lemma rf_refl' (Y : Scheme.{u}) {U : Y.Opens} (h : U ≤ U) (x : Γ(Y, U)) : rf Y h x = x := by
  have : (homOfLE h).op = 𝟙 (op U) := rfl
  simp only [rf, this, Y.presheaf.map_id]; rfl

lemma pushforward_smul {Y' : Scheme.{u}} (g : Y' ⟶ Y) (H : Y'.Modules) {U : Y.Opens}
    (r : Γ(Y, U)) (x : Γ((Scheme.Modules.pushforward g).obj H, U)) :
    r • x = (g.app U).hom r • (show Γ(H, g ⁻¹ᵁ U) from x) := rfl

lemma pullbackTo_rel_iff {Y' : Scheme.{u}} (g : Y' ⟶ Y) (c : PicCocycle V) (H : Y'.Modules)
    (x : ∀ i, Γ(H, g ⁻¹ᵁ V i)) (i j : ι) :
    rs ((Scheme.Modules.pushforward g).obj H) (inf_le_left : V i ⊓ V j ≤ V i) (x i) =
      (c.u i j : Γ(Y, V i ⊓ V j)) •
        rs ((Scheme.Modules.pushforward g).obj H) (inf_le_right : V i ⊓ V j ≤ V j) (x j) ↔
    rs H (inf_le_left : g ⁻¹ᵁ V i ⊓ g ⁻¹ᵁ V j ≤ g ⁻¹ᵁ V i) (x i) =
      ((c.pullbackTo g (fun i => g ⁻¹ᵁ V i) (fun _ => rfl)).u i j :
        Γ(Y', g ⁻¹ᵁ V i ⊓ g ⁻¹ᵁ V j)) •
        rs H (inf_le_right : g ⁻¹ᵁ V i ⊓ g ⁻¹ᵁ V j ≤ g ⁻¹ᵁ V j) (x j) := by
  have hu : ((c.pullbackTo g (fun i ↦ g ⁻¹ᵁ V i) (fun _ => rfl)).u i j :
      Γ(Y', g ⁻¹ᵁ V i ⊓ g ⁻¹ᵁ V j)) = (g.app (V i ⊓ V j)).hom (c.u i j) := by
    change rf Y' _ ((g.app (V i ⊓ V j)).hom (c.u i j)) = _
    exact rf_refl' Y' (U := g ⁻¹ᵁ (V i ⊓ V j)) le_rfl _
  rw [hu, pushforward_smul]
  rfl

theorem exists_psi {Y' : Scheme.{u}} (g : Y' ⟶ Y) (c : PicCocycle V) {N : Y.Modules}
    {N' : Y'.Modules} (T : CocycleTriv c N)
    (T' : CocycleTriv (c.pullbackTo g (fun i => g ⁻¹ᵁ V i) (fun _ => rfl)) N')
    (hV : (⨆ i, V i) = ⊤) :
    ∃ ψ : N ⟶ (Scheme.Modules.pushforward g).obj N',
      ∀ i, ψ.app (V i) (T.t i) = T'.t i :=
  T.exists_hom hV (H := (Scheme.Modules.pushforward g).obj N') (fun i => T'.t i)
    fun i j => (pullbackTo_rel_iff g c N' (fun i => T'.t i) i j).mpr (T'.rel i j)

/-- **Naturality of cocycle-trivialised modules under pullback.** -/
theorem pullback_iso {Y' : Scheme.{u}} (g : Y' ⟶ Y) (c : PicCocycle V) {N : Y.Modules}
    {N' : Y'.Modules} (T : CocycleTriv c N)
    (T' : CocycleTriv (c.pullbackTo g (fun i => g ⁻¹ᵁ V i) (fun _ => rfl)) N')
    (hV : (⨆ i, V i) = ⊤) (hW : (⨆ i, g ⁻¹ᵁ V i) = ⊤) :
    Nonempty ((Scheme.Modules.pullback g).obj N ≅ N') := by
  obtain ⟨ψb, hψb⟩ := exists_psi g c T T' hV
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  let ψ : (Scheme.Modules.pullback g).obj N ⟶ N' := (adj.homEquiv _ _).symm ψb
  have key : ∀ H : Y'.Modules, Function.Bijective
      (fun χ : N' ⟶ H => ψb ≫ (Scheme.Modules.pushforward g).map χ) := by
    intro H
    constructor
    · intro χ₁ χ₂ hχ
      refine T'.hom_ext hW fun i => ?_
      have := congrArg (fun f : N ⟶ (Scheme.Modules.pushforward g).obj H => f.app (V i) (T.t i)) hχ
      change χ₁.app (g ⁻¹ᵁ V i) (ψb.app (V i) (T.t i)) = χ₂.app (g ⁻¹ᵁ V i) (ψb.app (V i) (T.t i))
        at this
      rwa [hψb] at this
    · intro θ
      let hh : ∀ i, Γ(H, g ⁻¹ᵁ V i) := fun i => θ.app (V i) (T.t i)
      have hrel : ∀ i j, rs ((Scheme.Modules.pushforward g).obj H) (inf_le_left : V i ⊓ V j ≤ V i)
          (hh i) = (c.u i j : Γ(Y, V i ⊓ V j)) •
          rs ((Scheme.Modules.pushforward g).obj H) (inf_le_right : V i ⊓ V j ≤ V j) (hh j) := by
        intro i j
        have e := congrArg (θ.app (V i ⊓ V j)) (T.rel i j)
        rw [Scheme.Modules.Hom.app_smul] at e
        exact (app_rs θ _ _).symm.trans (e.trans (congrArg _ (app_rs θ _ _)))
      obtain ⟨χ, hχ⟩ := T'.exists_hom hW hh
        (fun i j => (pullbackTo_rel_iff g c H hh i j).mp (hrel i j))
      refine ⟨χ, T.hom_ext hV fun i => ?_⟩
      change χ.app (g ⁻¹ᵁ V i) (ψb.app (V i) (T.t i)) = hh i
      rw [hψb]
      exact hχ i
  have hbij : ∀ H : Y'.Modules, Function.Bijective (fun χ : N' ⟶ H => ψ ≫ χ) := by
    intro H
    have : (fun χ : N' ⟶ H => ψ ≫ χ) =
        (adj.homEquiv _ _).symm ∘ (fun χ => ψb ≫ (Scheme.Modules.pushforward g).map χ) := by
      funext χ
      apply (adj.homEquiv _ _).injective
      simp [ψ, Adjunction.homEquiv_naturality_right]
    rw [this]
    exact (Equiv.bijective _).comp (key H)
  haveI : IsIso ψ := isIso_of_coyoneda_map_bijective ψ hbij
  exact ⟨asIso ψ⟩

end CocycleTriv

end KLOS.Descent.Glue

end
