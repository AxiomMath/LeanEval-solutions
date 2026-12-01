module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Transversality

set_option maxSynthPendingDepth 3

/-!
# `φ`-transport of the topological predicates of cluster L-link

For a homeomorphism `φ : X ≃ₜ Y` and relations `saX`, `saY` on prime divisors with
`hsa : ∀ x y, saX x y ↔ saY (φ x) (φ y)` (input: cluster L-sim proves this for the true `~sa`,
`saOf`), every predicate of `Defs.lean` is transported.  All statements are purely topological
(difficulty: easy; image of closures/intersections/dimensions under a homeomorphism).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
  KLOS.LeanEvalDefs

universe u

namespace KLOS

namespace Link

variable {X Y : Scheme.{u}}

/-- `~sa` is preserved by `φ` (to be proved by cluster L-sim for `saOf`). -/
def SaPreserved (φ : X ≃ₜ Y) (saX : CodimOne X → CodimOne X → Prop)
    (saY : CodimOne Y → CodimOne Y → Prop) : Prop :=
  ∀ x y, saX x y ↔ saY (codimOneEquiv φ x) (codimOneEquiv φ y)

variable {φ : X ≃ₜ Y} {saX : CodimOne X → CodimOne X → Prop} {saY : CodimOne Y → CodimOne Y → Prop}

theorem SaPreserved.iff (hsa : SaPreserved φ saX saY) (x y : CodimOne X) :
    saY (codimOneEquiv φ x) (codimOneEquiv φ y) ↔ saX x y :=
  (hsa x y).symm

theorem PD_map (x : CodimOne X) : PD (codimOneEquiv φ x) = φ '' PD x := by
  unfold PD
  rw [codimOneEquiv_apply, ← Set.image_singleton]
  exact (φ.image_closure _).symm

theorem topologicalKrullDim_image (W : Set X) :
    topologicalKrullDim (φ '' W) = topologicalKrullDim W :=
  (topologicalKrullDim_eq_of_homeomorph (φ.image W)).symm

theorem isLinked_map (hsa : SaPreserved φ saX saY) (Z W : Set X) (HZ HW : CodimOne X) :
    IsLinked saX Z W HZ HW ↔
      IsLinked saY (φ '' Z) (φ '' W) (codimOneEquiv φ HZ) (codimOneEquiv φ HW) := by
  unfold IsLinked
  rw [(codimOneEquiv φ).surjective.exists]
  simp only [PD_map, ← Set.image_inter φ.injective, φ.injective.image_injective.eq_iff,
    hsa.iff]

theorem freeLinking_map (hsa : SaPreserved φ saX saY) (H₀ : CodimOne X) (Z W : Set X) :
    FreeLinking saX H₀ Z W ↔
      FreeLinking saY (codimOneEquiv φ H₀) (φ '' Z) (φ '' W) := by
  unfold FreeLinking
  rw [(Set.image_surjective.2 φ.surjective).exists]
  refine exists_congr fun S => ?_
  have hcl : ∀ s : X, IsClosed ({φ s} : Set Y) ↔ IsClosed ({s} : Set X) := fun s => by
    rw [← Set.image_singleton, φ.isClosed_image]
  simp only [Set.finite_image_iff φ.injective.injOn, Set.forall_mem_image, hcl,
    (codimOneEquiv φ).surjective.forall, PD_map, Set.disjoint_image_iff φ.injective, hsa.iff,
    isLinked_map hsa]

theorem isIrreducible_image_iff (W : Set X) : IsIrreducible (φ '' W) ↔ IsIrreducible W := by
  refine ⟨fun h => ?_, fun h => h.image _ φ.continuous.continuousOn⟩
  have := h.image _ φ.symm.continuous.continuousOn
  rwa [Set.image_image, show (fun x => φ.symm (φ x)) = id from funext (by simp), Set.image_id]
    at this

theorem isLisci_map (hsa : SaPreserved φ saX saY) (n r : ℕ) (H₀ : CodimOne X) (W : Set X) :
    IsLisci saX n r H₀ W ↔ IsLisci saY n r (codimOneEquiv φ H₀) (φ '' W) := by
  unfold IsLisci
  rw [φ.isClosed_image, isIrreducible_image_iff, topologicalKrullDim_image]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [(Equiv.piCongrRight fun _ : Fin (n - r) => codimOneEquiv φ).surjective.exists]
  refine exists_congr fun H => ?_
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, hsa.iff, PD_map]
  rw [← Set.image_iInter φ.bijective, φ.injective.image_injective.eq_iff]

theorem embedPred_map (hsa : SaPreserved φ saX saY) (n r : ℕ) (p q : X) :
    EmbedPred saX n r p q ↔ EmbedPred saY n r (φ p) (φ q) := by
  unfold EmbedPred
  rw [(codimOneEquiv φ).surjective.exists]
  refine exists_congr fun H₀ => ?_
  rw [hsa.iff]
  refine and_congr_right fun _ => ?_
  rw [(Set.image_surjective.2 φ.surjective).exists]
  refine exists_congr fun Z => ?_
  rw [(Set.image_surjective.2 φ.surjective).exists]
  refine exists_congr fun W => ?_
  rw [φ.isClosed_image, isIrreducible_image_iff, topologicalKrullDim_image, isLisci_map hsa,
    freeLinking_map hsa, ← Set.image_inter φ.injective, ← Set.image_singleton,
    φ.injective.image_injective.eq_iff, φ.injective.mem_set_image]

/-- `Q4` is transported by `φ`. -/
theorem q4_map (hsa : SaPreserved φ saX saY) (n r : ℕ) (Z₁ Z₂ : Set X) :
    Q4 saX n r Z₁ Z₂ ↔ Q4 saY n r (φ '' Z₁) (φ '' Z₂) := by
  unfold Q4
  let I₁ : Z₁ ≃ φ '' Z₁ := φ.toEquiv.image Z₁
  let I₂ : Z₂ ≃ φ '' Z₂ := φ.toEquiv.image Z₂
  have h1 : ∀ x : Z₁, (I₁ x).1 = φ x.1 := fun x => rfl
  have h2 : ∀ x : Z₂, (I₂ x).1 = φ x.1 := fun x => rfl
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨I₁.symm.trans (β.trans I₂), ?_⟩
    rw [I₁.surjective.forall]
    intro x
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, h1, h2]
    rw [← embedPred_map hsa, ← embedPred_map hsa]
    exact hβ x
  · rintro ⟨β, hβ⟩
    refine ⟨I₁.trans (β.trans I₂.symm), fun x => ?_⟩
    have := hβ (I₁ x)
    have e : ∀ x : Z₁, φ (I₁.trans (β.trans I₂.symm) x).1 = (β (I₁ x)).1 := fun x => by
      simp only [Equiv.trans_apply]
      rw [← h2, Equiv.apply_symm_apply]
    rw [embedPred_map hsa, embedPred_map hsa, e x, ← h1]
    exact this

theorem kPointPred_map (hsa : SaPreserved φ saX saY) (n r : ℕ) (p : X) :
    KPointPred saX n r p ↔ KPointPred saY n r (φ p) := by
  unfold KPointPred
  rw [(codimOneEquiv φ).surjective.exists]
  refine exists_congr fun H₀ => ?_
  rw [hsa.iff]
  refine and_congr_right fun _ => ?_
  rw [(Set.image_surjective.2 φ.surjective).exists]
  refine exists_congr fun Z => ?_
  rw [(Set.image_surjective.2 φ.surjective).exists]
  refine exists_congr fun W => ?_
  rw [isLisci_map hsa, isLisci_map hsa, freeLinking_map hsa, ← Set.image_inter φ.injective,
    ← Set.image_singleton, φ.injective.image_injective.eq_iff]

theorem linkingDetermines_map (hsa : SaPreserved φ saX saY) (H₀ : CodimOne X) (Z W₁ W₂ : Set X) :
    LinkingDetermines saX H₀ Z W₁ W₂ ↔
      LinkingDetermines saY (codimOneEquiv φ H₀) (φ '' Z) (φ '' W₁) (φ '' W₂) := by
  unfold LinkingDetermines
  rw [(Set.image_surjective.2 φ.surjective).exists]
  refine exists_congr fun S => ?_
  have hcl : ∀ s : X, IsClosed ({φ s} : Set Y) ↔ IsClosed ({s} : Set X) := fun s => by
    rw [← Set.image_singleton, φ.isClosed_image]
  have hir : ∀ (W : Set X) (HW : CodimOne X), IsIrreducible (φ '' W ∩ φ '' PD HW) ↔
      IsIrreducible (W ∩ PD HW) := fun W HW => by
    rw [← Set.image_inter φ.injective, isIrreducible_image_iff]
  simp only [Set.finite_image_iff φ.injective.injOn, Set.forall_mem_image, hcl,
    (codimOneEquiv φ).surjective.forall, PD_map, Set.disjoint_image_iff φ.injective, hsa.iff,
    isLinked_map hsa, hir]

theorem minRestrictive_map (hsa : SaPreserved φ saX saY) (n r : ℕ) (H₀ : CodimOne X)
    (Z W : Set X) :
    MinRestrictive saX n r H₀ Z W ↔
      MinRestrictive saY n r (codimOneEquiv φ H₀) (φ '' Z) (φ '' W) := by
  unfold MinRestrictive
  rw [(Set.image_surjective.2 φ.surjective).forall]
  refine forall_congr' fun W₂ => ?_
  rw [isLisci_map hsa, ← Set.image_inter φ.injective, ← Set.image_inter φ.injective,
    φ.injective.image_injective.eq_iff, linkingDetermines_map hsa]

/-- `Q3` is transported by `φ`. -/
theorem q3_map (hsa : SaPreserved φ saX saY) (n r : ℕ) (C : Set X) (H : CodimOne X) :
    Q3 saX n r C H ↔ Q3 saY n r (φ '' C) (codimOneEquiv φ H) := by
  unfold Q3
  rw [minRestrictive_map hsa, PD_map]

end Link

end KLOS

end
