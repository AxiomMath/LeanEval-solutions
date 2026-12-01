module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedMult9
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedPtsBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmCS1

set_option maxSynthPendingDepth 3

/-!
# Coordinates of sections at a rational point, and the evaluation lemma (node `HT-3`)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Stacks.Ample

namespace KLOS.MordellWeil.Height.Asm

universe u v

variable {L : Type u} [Field L]

/-- The coordinate in `L` of a section `s` of `M` at the rational point `z`, in the
trivialisation `φ` of `z^* M`. -/
def coordAt {Y : Scheme.{u}} (z : SpecL L ⟶ Y) (M : Y.Modules)
    (φ : (Scheme.Modules.pullback z).obj M ≅ unitModule (SpecL L)) (s : Γ(M, ⊤)) : L :=
  (ιG L).symm (Scheme.Modules.Hom.app φ.hom ⊤ (pullbackGlobalSections z M s) : Γ(SpecL L, ⊤))

/-- The set of coordinate vectors `(φ (z^* σ_i))_i` of the family `σ` at the rational point `z`,
for all trivialisations `φ` of `z^* M`. -/
def CoordSet {Y : Scheme.{u}} (z : SpecL L ⟶ Y) (M : Y.Modules) {ι : Type*}
    (σ : ι → Γ(M, ⊤)) : Set (ι → L) :=
  {v | ∃ φ : (Scheme.Modules.pullback z).obj M ≅ unitModule (SpecL L),
    v = fun i => coordAt z M φ (σ i)}

section CoordSet

variable {Y : Scheme.{u}} (z : SpecL L ⟶ Y) (M : Y.Modules) [IsInvertibleModule Y M]

/-- **EXTERNAL (triviality).**  Every invertible module on `Spec L` (here `z^* M`) is trivial. -/
theorem nonempty_iso_unit_pullback :
    Nonempty ((Scheme.Modules.pullback z).obj M ≅ unitModule (SpecL L)) := by
  letI : IsInvertibleModule (SpecL L) ((Scheme.Modules.pullback z).obj M) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback z M
  obtain ⟨s, hs⟩ := exists_global_nonvanishing ((Scheme.Modules.pullback z).obj M)
  obtain ⟨e, -⟩ := exists_unit_iso L s _ hs
  exact ⟨e.symm⟩

theorem app_coordAt {Y : Scheme.{u}} (z : SpecL L ⟶ Y) (M : Y.Modules)
    (φ : (Scheme.Modules.pullback z).obj M ≅ unitModule (SpecL L)) (s : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app φ.hom ⊤ (pullbackGlobalSections z M s) = uSec L (coordAt z M φ s) :=
  ((ιG L).apply_symm_apply
    (Scheme.Modules.Hom.app φ.hom ⊤ (pullbackGlobalSections z M s) : Γ(SpecL L, ⊤))).symm

theorem CoordSet.nonempty {ι : Type*} (σ : ι → Γ(M, ⊤)) : (CoordSet z M σ).Nonempty := by
  obtain ⟨φ⟩ := nonempty_iso_unit_pullback z M
  exact ⟨_, φ, rfl⟩

/-- **EXTERNAL.** Scaling by a nonzero scalar stays in `CoordSet`. -/
theorem CoordSet.smul_mem {ι : Type*} {σ : ι → Γ(M, ⊤)} {v : ι → L} (hv : v ∈ CoordSet z M σ)
    {a : L} (ha : a ≠ 0) : a • v ∈ CoordSet z M σ := by
  obtain ⟨φ, rfl⟩ := hv
  obtain ⟨e, he⟩ := exists_unit_iso_smul L ha
  refine ⟨φ ≪≫ e, funext fun i => ?_⟩
  have h1 : Scheme.Modules.Hom.app (φ ≪≫ e).hom ⊤ (pullbackGlobalSections z M (σ i))
      = Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.Hom.app φ.hom ⊤
          (pullbackGlobalSections z M (σ i))) := rfl
  rw [app_coordAt z M φ] at h1
  rw [app_uSec L e.hom, he] at h1
  have h6 : ιG L (coordAt z M (φ ≪≫ e) (σ i)) = ιG L (a * coordAt z M φ (σ i)) := by
    have h7 : (uSec L (coordAt z M (φ ≪≫ e) (σ i)) : Γ(SpecL L, ⊤)) =
        ιG L (coordAt z M φ (σ i)) * ιG L a :=
      (app_coordAt z M (φ ≪≫ e) (σ i)).symm.trans h1
    show (uSec L (coordAt z M (φ ≪≫ e) (σ i)) : Γ(SpecL L, ⊤)) = _
    rw [h7, map_mul, mul_comm]
  exact ((ιG L).injective h6).symm

/-- **EXTERNAL.** Two trivialisations give proportional coordinate vectors. -/
theorem CoordSet.exists_smul {ι : Type*} {σ : ι → Γ(M, ⊤)} {v w : ι → L}
    (hv : v ∈ CoordSet z M σ) (hw : w ∈ CoordSet z M σ) : ∃ a : L, a ≠ 0 ∧ w = a • v := by
  obtain ⟨φ, rfl⟩ := hv
  obtain ⟨φ', rfl⟩ := hw
  let β : unitModule (SpecL L) ≅ unitModule (SpecL L) := φ.symm ≪≫ φ'
  have hβ : ∀ i, Scheme.Modules.Hom.app β.hom ⊤ (uSec L (coordAt z M φ (σ i)))
      = uSec L (coordAt z M φ' (σ i)) := by
    intro i
    rw [← app_coordAt z M φ, ← app_coordAt z M φ']
    have h2 := AlgebraicGeometry.SectionsEqualizer.moduleIso_hom_inv_app φ.symm
      (pullbackGlobalSections z M (σ i))
    show Scheme.Modules.Hom.app φ'.hom ⊤ (Scheme.Modules.Hom.app φ.inv ⊤ (Scheme.Modules.Hom.app φ.hom ⊤ _)) = _
    have h3 : Scheme.Modules.Hom.app φ.inv ⊤ (Scheme.Modules.Hom.app φ.hom ⊤
        (pullbackGlobalSections z M (σ i))) = pullbackGlobalSections z M (σ i) := h2
    rw [h3]
  set u : Γ(SpecL L, ⊤) := (Scheme.Modules.Hom.app β.hom ⊤ (uOne L) : Γ(SpecL L, ⊤)) with hu
  have hkey : ∀ i, coordAt z M φ' (σ i) = coordAt z M φ (σ i) * (ιG L).symm u := by
    intro i
    have h2 := hβ i
    rw [app_uSec L β.hom] at h2
    apply (ιG L).injective
    have h3 : (ιG L (coordAt z M φ (σ i)) : Γ(SpecL L, ⊤)) * u = ιG L (coordAt z M φ' (σ i)) := h2
    rw [map_mul, RingEquiv.apply_symm_apply, h3]
  refine ⟨(ιG L).symm u, ?_, ?_⟩
  · intro h0
    have hu0 : u = 0 := by simpa using congrArg (ιG L) h0
    have h1 : Scheme.Modules.Hom.app β.hom ⊤ (uOne L) = 0 := hu0
    have h4 := AlgebraicGeometry.SectionsEqualizer.moduleIso_hom_inv_app β.symm (uOne L)
    have h5 : Scheme.Modules.Hom.app β.inv ⊤ (Scheme.Modules.Hom.app β.hom ⊤ (uOne L))
        = uOne L := h4
    rw [h1, map_zero] at h5
    exact one_ne_zero (show (1 : Γ(SpecL L, ⊤)) = 0 from h5.symm)
  · funext i
    rw [hkey i]
    simp [mul_comm]

/-- **EXTERNAL.** If `σ` generates `M` (stalkwise), the coordinate vectors are nonzero. -/
theorem CoordSet.ne_zero {ι : Type*} {σ : ι → Γ(M, ⊤)}
    (hσ : Stacks.ProjectiveFromSections.GeneratesStalks σ) {v : ι → L} (hv : v ∈ CoordSet z M σ) :
    v ≠ 0 := by
  letI : IsInvertibleModule (SpecL L) ((Scheme.Modules.pullback z).obj M) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback z M
  obtain ⟨φ, rfl⟩ := hv
  intro h
  obtain ⟨i, hi⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks
    σ hσ (z.base (Classical.arbitrary (SpecL L)))
  have hi' := Stacks.TwistPullbackPinned.mem_nonvanishingLocus_pullbackGlobalSections
    z M (σ i) hi
  have hc : coordAt z M φ (σ i) = 0 := congrFun h i
  have h0 : pullbackGlobalSections z M (σ i) = 0 := by
    have h1 : Scheme.Modules.Hom.app φ.hom ⊤ (pullbackGlobalSections z M (σ i)) = 0 := by
      rw [app_coordAt, hc]
      exact map_zero _
    have h2 := AlgebraicGeometry.SectionsEqualizer.moduleIso_hom_inv_app φ.symm
      (pullbackGlobalSections z M (σ i))
    have h3 : Scheme.Modules.Hom.app φ.inv ⊤ (Scheme.Modules.Hom.app φ.hom ⊤
        (pullbackGlobalSections z M (σ i))) = pullbackGlobalSections z M (σ i) := h2
    rw [← h3, h1]
    exact map_zero _
  rw [h0, nonvanishingLocus_zero] at hi'
  exact hi'

end CoordSet

end KLOS.MordellWeil.Height.Asm

end
