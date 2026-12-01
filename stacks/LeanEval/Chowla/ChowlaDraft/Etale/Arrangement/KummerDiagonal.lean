module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstantExtensionByZeroSections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ExtensionTorsor
public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCover
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.KummerCore

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Sections of the unit sheaf over a clopen decomposition; diagonal of a Kummer cover

Auxiliary results for `GenPosArrangement.exists_linearIndependent_pair_pushforward_unit`.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft.KummerCore

variable {X : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime]

/-- Sections of the unit sheaf over an étale `X`-scheme `T` are locally constant functions. -/
noncomputable def unitSectionsLcEquiv (T : X.Etale) :
    ((ExtensionTorsor.unitSheaf (X := X) ℓ).obj.obj (op T)) ≃ₗ[ZMod ℓ]
      LocallyConstant T.left (ULift.{u + 1} (ZMod ℓ)) :=
  LinearEquiv.ofBijective
    ((constantSheafToSmallEtaleLocallyConstantMapsModule.{u, 0} (ZMod ℓ) X
      (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))).hom.app (op T)).hom
    (ConcreteCategory.bijective_of_isIso _)

/-- If an étale `X`-scheme `T` is disconnected by a nontrivial clopen set `C`, the constant sheaf `Λ`
has two linearly independent sections over `T` (the indicator functions of `C` and of `Cᶜ`). -/
theorem exists_linearIndependent_pair_unit_sections (T : X.Etale) (C : Set T.left)
    (hC : IsClopen C) (h1 : C.Nonempty) (h2 : Cᶜ.Nonempty) :
    ∃ a b : (ExtensionTorsor.unitSheaf (X := X) ℓ).obj.obj (op T),
      LinearIndependent (ZMod ℓ) ![a, b] := by
  classical
  let e := unitSectionsLcEquiv ℓ T
  let one : LocallyConstant T.left (ULift.{u + 1} (ZMod ℓ)) := LocallyConstant.const _ 1
  let ind : LocallyConstant T.left (ULift.{u + 1} (ZMod ℓ)) :=
    (LocallyConstant.ofIsClopen hC).map (fun b => if b = 0 then 1 else 0)
  refine ⟨e.symm one, e.symm ind, ?_⟩
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h' := congrArg e h
  rw [map_add, map_smul, map_smul, map_zero, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply] at h'
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  have hp' := congrArg (fun f : LocallyConstant T.left (ULift.{u + 1} (ZMod ℓ)) => (f p).down) h'
  have hq' := congrArg (fun f : LocallyConstant T.left (ULift.{u + 1} (ZMod ℓ)) => (f q).down) h'
  simp [one, ind, LocallyConstant.ofIsClopen, hp, hq] at hp' hq'
  rw [if_neg hq] at hq'
  simp at hq'
  subst hq'
  simp at hp'
  exact ⟨rfl, hp'⟩

end ChowlaDraft.KummerCore

namespace ChowlaDraft.QuadraticCover

variable {A : Type u} [CommRing A] (G : A)

/-- The deck involution `Y ↦ -Y` of the quadratic cover has no fixed `W`-points. -/
theorem isEmpty_of_comp_signAut_one (h2 : IsUnit (2 : A)) (hG : IsUnit G) {W : Scheme.{u}}
    (m : W ⟶ Spec (.of (Ring G)))
    (hm : m ≫ Spec.map (CommRingCat.ofHom (signAut (G := G) 1).toRingHom) = m) :
    IsEmpty W := by
  by_contra hW
  rw [not_isEmpty_iff] at hW
  haveI : Nonempty (⊤ : W.Opens) := ⟨⟨hW.some, trivial⟩⟩
  haveI : Nontrivial Γ(W, ⊤) := inferInstance
  let R := CommRingCat.of (Ring G)
  let φ : R ⟶ Γ(W, ⊤) := (Scheme.ΓSpecIso R).inv ≫ m.appTop
  have h1 : φ = CommRingCat.ofHom (signAut (G := G) 1).toRingHom ≫ φ := by
    have := congrArg Scheme.Hom.appTop hm
    rw [Scheme.Hom.comp_appTop] at this
    have e : (Spec.map (CommRingCat.ofHom (signAut (G := G) 1).toRingHom)).appTop =
        (Scheme.ΓSpecIso R).hom ≫ CommRingCat.ofHom (signAut (G := G) 1).toRingHom ≫
          (Scheme.ΓSpecIso R).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, Scheme.ΓSpecIso_naturality]
    rw [e] at this
    simp only [φ]
    nth_rewrite 1 [← this]
    simp
  have h2' : IsUnit (2 : Γ(W, ⊤)) := by
    have := (h2.map (algebraMap A (Ring G))).map φ.hom
    rwa [map_ofNat, map_ofNat] at this
  have hr : φ (AdjoinRoot.root (poly G)) = 0 := by
    have e1 : φ (AdjoinRoot.root (poly G)) = φ (signAut (G := G) 1 (AdjoinRoot.root (poly G))) := by
      conv_lhs => rw [h1]
      rfl
    rw [signAut_root] at e1
    simp [signRoot] at e1
    exact (h2'.mul_right_eq_zero).1 (by linear_combination e1)
  have hg : IsUnit (φ (algebraMap A (Ring G) G)) := (hG.map (algebraMap A (Ring G))).map φ.hom
  rw [← root_sq, map_pow, hr] at hg
  simp at hg

end ChowlaDraft.QuadraticCover

namespace ChowlaDraft.KummerCore

/-- The diagonal of `Y ×_U Y₀ → Y` is a clopen subset, and for a fixed-point-free involution `σ`
of `Y₀` over `U` it is neither empty nor everything. -/
theorem exists_clopen_diagonal {U Y₀ S : Scheme.{u}} (π : Y₀ ⟶ U) [Etale π] [IsSeparated π]
    (σ : Y₀ ⟶ Y₀) (hσ : σ ≫ π = π)
    (hfix : ∀ (W : Scheme.{u}) (m : W ⟶ Y₀), m ≫ σ = m → IsEmpty W) (s : S ⟶ U)
    [Nonempty ↥(pullback s π)] :
    ∃ C : Set ↥(pullback (pullback.fst s π ≫ s) π), IsClopen C ∧ C.Nonempty ∧ Cᶜ.Nonempty := by
  let p1 := pullback.fst s π
  let p2 := pullback.snd s π
  let f := pullback.fst (p1 ≫ s) π
  let Δ : pullback s π ⟶ pullback (p1 ≫ s) π := pullback.lift (𝟙 _) p2 (by simp [p1, p2, pullback.condition])
  let Δ' : pullback s π ⟶ pullback (p1 ≫ s) π :=
    pullback.lift (𝟙 _) (p2 ≫ σ) (by simp [p1, p2, hσ, pullback.condition])
  have hΔ : Δ ≫ f = 𝟙 _ := pullback.lift_fst _ _ _
  have hΔ' : Δ' ≫ f = 𝟙 _ := pullback.lift_fst _ _ _
  haveI : Etale f := inferInstance
  haveI : Etale Δ := by
    haveI : Etale (Δ ≫ f) := by rw [hΔ]; infer_instance
    exact Etale.of_comp Δ f
  haveI : IsClosedImmersion Δ := by
    haveI : IsClosedImmersion (Δ ≫ f) := by rw [hΔ]; infer_instance
    exact IsClosedImmersion.of_comp Δ f
  have hdisj : Disjoint (Set.range Δ) (Set.range Δ') := by
    rw [Set.disjoint_left]
    rintro z ⟨y1, rfl⟩ ⟨y2, hy⟩
    obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback y1 y2 hy.symm
    let a := pullback.fst Δ Δ'
    let b := pullback.snd Δ Δ'
    have hab : a ≫ Δ = b ≫ Δ' := pullback.condition
    have hab' : a = b := by
      have := congrArg (· ≫ f) hab
      simpa [hΔ, hΔ'] using this
    have hm : (a ≫ p2) ≫ σ = a ≫ p2 := by
      have := congrArg (· ≫ pullback.snd (p1 ≫ s) π) hab
      simp only [Category.assoc] at this
      have e1 : Δ ≫ pullback.snd (p1 ≫ s) π = p2 := pullback.lift_snd _ _ _
      have e2 : Δ' ≫ pullback.snd (p1 ≫ s) π = p2 ≫ σ := pullback.lift_snd _ _ _
      rw [e1, e2, ← hab'] at this
      rw [Category.assoc]
      exact this.symm
    exact (hfix _ _ hm).false w
  obtain ⟨y⟩ := ‹Nonempty ↥(pullback s π)›
  refine ⟨Set.range Δ, ⟨Δ.isClosedEmbedding.isClosed_range, Δ.isOpenMap.isOpen_range⟩,
    ⟨Δ y, y, rfl⟩, ⟨Δ' y, ?_⟩⟩
  exact fun h => Set.disjoint_left.1 hdisj h ⟨y, rfl⟩

end ChowlaDraft.KummerCore
