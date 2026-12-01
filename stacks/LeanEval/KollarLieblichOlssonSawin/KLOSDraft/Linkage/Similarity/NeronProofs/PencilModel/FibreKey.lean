module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Factorization

set_option maxSynthPendingDepth 3

/-!
# Pencil model: the fibre of the graph over a rational point

Let `S` be a scheme over a field `K`, `L` an invertible module with sections `s₀, s₁`. The pencil
member at `t ∈ K` is the zero scheme of `s₀ + t • s₁`; the graph `Γ ⊆ 𝔸¹_S` is the zero scheme of the
universal section. This file proves that the pencil member `C_t` is the fibre of `Γ → 𝔸¹_S` over the
section `σ_t : S → 𝔸¹_S` (and over the `K`-point `t`), via `IsPullback` squares.

## Main results
* `KLOS.Lsim.lineSec` : the section `σ_t : S ⟶ 𝔸¹_S`.
* `KLOS.Lsim.pencil_pbGS_eq_zero_iff` : vanishing of the pulled-back graph section along `g ≫ σ_t` iff `g` factors through `C_t`.
* `KLOS.Lsim.zeroScheme_pencil_eq_comap` : zero scheme of the pencil member is the comap of the graph's.
* `KLOS.Lsim.pencilToGraph` : the inclusion `C_t ⟶ Γ`.
* `KLOS.Lsim.isPullback_pencilToGraph`, `KLOS.Lsim.isPullback_pencil_line` : `C_t` is the fibre of `Γ` over `σ_t`, resp. over `t`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K]

theorem resSec_eq_pbGS {W Y : Scheme.{u}} (f : W ⟶ Y) (M : Y.Modules) (s : Γ(M, ⊤)) :
    resSec f M s = pullbackGlobalSections f M s := by
  exact (SectionsEqualizer.pullbackGlobalSections_unit f M s).symm

theorem resSec_add_fm {W Y : Scheme.{u}} (f : W ⟶ Y) (M : Y.Modules) (s s' : Γ(M, ⊤)) :
    resSec f M (s + s') = resSec f M s + resSec f M s' := by
  simp only [resSec_eq_pbGS, map_add]


variable (gS : S ⟶ Spec (.of K)) (t : K)

/-- The section `σ_t : S ⟶ 𝔸¹_S` with coordinate `t`. -/
def lineSec : S ⟶ 𝔸(PUnit.{u+1}; S) := AffineSpace.homOfVector (𝟙 S) (fun _ => algebraMapΓ gS t)

@[simp] theorem lineSec_base : lineSec gS t ≫ lineToBase S = 𝟙 S :=
  AffineSpace.homOfVector_over _ _

theorem lineSec_coord :
    (lineSec gS t).appTop (AffineSpace.coord S PUnit.unit) = algebraMapΓ gS t := by
  simp [lineSec]

theorem graphSec_pbGS_eq_zero_iff (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) {X : Scheme.{u}}
    (g' : X ⟶ 𝔸(PUnit.{u+1}; S)) (g : X ⟶ S) (hg : g' ≫ lineToBase S = g) :
    pullbackGlobalSections g' ((Scheme.Modules.pullback (lineToBase S)).obj L)
        (graphSec L s₀ s₁) = 0 ↔
      pullbackGlobalSections g L s₀ +
        g'.appTop (AffineSpace.coord S PUnit.unit) • pullbackGlobalSections g L s₁ = 0 := by
  subst hg
  have hinj := pullbackGlobalSections_injective_pullbackComp g' (lineToBase S) L
  set cmp := fun x : Γ((Scheme.Modules.pullback g').obj ((Scheme.Modules.pullback (lineToBase S)).obj L), ⊤) =>
      ((Scheme.Modules.pullbackComp g' (lineToBase S)).hom.app L).app ⊤ x with hcmp
  have key : cmp (pullbackGlobalSections g' ((Scheme.Modules.pullback (lineToBase S)).obj L)
        (graphSec L s₀ s₁)) =
      pullbackGlobalSections (g' ≫ lineToBase S) L s₀ +
        g'.appTop (AffineSpace.coord S PUnit.unit) •
          pullbackGlobalSections (g' ≫ lineToBase S) L s₁ := by
    unfold graphSec
    simp only [resSec_eq_pbGS, map_add, SectionsEqualizer.pullbackGlobalSections_smul, hcmp,
      Scheme.Modules.Hom.app_smul, SectionsEqualizer.pullbackGlobalSections_comp]
  rw [← key]
  have h0 : cmp 0 = 0 := by simp [hcmp]
  constructor
  · intro h; rw [h]; exact h0
  · intro h; exact hinj (h.trans h0.symm)

theorem pencil_pbGS_eq_zero_iff (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) {X : Scheme.{u}} (g : X ⟶ S) :
    pullbackGlobalSections (g ≫ lineSec gS t)
        ((Scheme.Modules.pullback (lineToBase S)).obj L) (graphSec L s₀ s₁) = 0 ↔
      pullbackGlobalSections g L (pencilSec L s₀ s₁ t gS) = 0 := by
  rw [graphSec_pbGS_eq_zero_iff L s₀ s₁ (g ≫ lineSec gS t) g (by simp)]
  simp only [pencilSec, map_add, SectionsEqualizer.pullbackGlobalSections_smul, Scheme.Hom.comp_appTop,
    CommRingCat.hom_comp, RingHom.comp_apply, lineSec_coord]

section Ideal

variable (L : S.Modules) [SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L]
  (s₀ s₁ : Γ(L, ⊤))

theorem zeroScheme_pencil_eq_comap :
    Stacks.Divisors.zeroScheme S L (pencilSec L s₀ s₁ t gS) =
      (Stacks.Divisors.zeroScheme 𝔸(PUnit.{u+1}; S) ((Scheme.Modules.pullback (lineToBase S)).obj L)
        (graphSec L s₀ s₁)).comap (lineSec gS t) := by
  have key : ∀ {Y : Scheme.{u}} (g : Y ⟶ S),
      Stacks.Divisors.zeroScheme S L (pencilSec L s₀ s₁ t gS) ≤ g.ker ↔
        ((Stacks.Divisors.zeroScheme 𝔸(PUnit.{u+1}; S)
          ((Scheme.Modules.pullback (lineToBase S)).obj L) (graphSec L s₀ s₁)).comap
            (lineSec gS t)) ≤ g.ker := by
    intro Y g
    rw [← Stacks.Divisors.pullbackGlobalSections_eq_zero_iff_le_ker,
      Stacks.Divisors.comap_le_ker_iff, ← Stacks.Divisors.pullbackGlobalSections_eq_zero_iff_le_ker,
      pencil_pbGS_eq_zero_iff]
  set J := (Stacks.Divisors.zeroScheme 𝔸(PUnit.{u+1}; S)
    ((Scheme.Modules.pullback (lineToBase S)).obj L) (graphSec L s₀ s₁)).comap (lineSec gS t)
  set I := Stacks.Divisors.zeroScheme S L (pencilSec L s₀ s₁ t gS)
  apply le_antisymm
  · have := (key J.subschemeι).2 (by rw [Scheme.IdealSheafData.ker_subschemeι])
    rwa [Scheme.IdealSheafData.ker_subschemeι] at this
  · have := (key I.subschemeι).1 (by rw [Scheme.IdealSheafData.ker_subschemeι])
    rwa [Scheme.IdealSheafData.ker_subschemeι] at this

end Ideal

/-- The `K`-point `t` of `𝔸¹_K`. -/
def linePt (t : K) : Spec (.of K) ⟶ 𝔸(PUnit.{u+1}; Spec (.of K)) :=
  AffineSpace.homOfVector (𝟙 _) (fun _ => algebraMapΓ (𝟙 (Spec (.of K))) t)

@[simp] theorem linePt_base : linePt t ≫ 𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K) = 𝟙 _ :=
  AffineSpace.homOfVector_over _ _

theorem linePt_coord :
    (linePt t).appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit) =
      algebraMapΓ (𝟙 (Spec (.of K))) t := by
  simp [linePt]

theorem lineSec_map : lineSec gS t ≫ AffineSpace.map PUnit.{u+1} gS = gS ≫ linePt t := by
  apply AffineSpace.hom_ext
  · simp
  · intro i
    cases i
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
      AffineSpace.map_appTop_coord, lineSec_coord, linePt_coord]
    simp only [algebraMapΓ, RingHom.comp_apply, Scheme.Hom.id_appTop, CommRingCat.hom_id,
      RingHom.id_apply]

theorem isPullback_lineSec :
    IsPullback (lineSec gS t) gS (AffineSpace.map PUnit.{u+1} gS) (linePt t) := by
  refine IsPullback.of_right (h₁₂ := lineToBase S) (h₂₂ := 𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K))
    ?_ (lineSec_map gS t) (AffineSpace.isPullback_map gS).flip
  simp only [lineSec_base, linePt_base]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

section Closed

variable (L : S.Modules) [SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L]
  (s₀ s₁ : Γ(L, ⊤))

theorem pencil_ker_le : (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S)
      ((Scheme.Modules.pullback (lineToBase S)).obj L) (graphSec L s₀ s₁)).subschemeι.ker ≤
    ((pencilZ L s₀ s₁ t gS).subschemeι ≫ lineSec gS t).ker := by
  rw [Scheme.IdealSheafData.ker_subschemeι]
  refine (Stacks.Divisors.comap_le_ker_iff _ _ _).1 ?_
  have h := zeroScheme_pencil_eq_comap gS t L s₀ s₁
  refine le_of_eq_of_le h.symm ?_
  show (pencilZ L s₀ s₁ t gS) ≤ (pencilZ L s₀ s₁ t gS).subschemeι.ker
  rw [Scheme.IdealSheafData.ker_subschemeι]

/-- The inclusion `C_t ⟶ Γ`. -/
def pencilToGraph : pencilMember L s₀ s₁ t gS ⟶ graphZ L s₀ s₁ :=
  IsClosedImmersion.lift (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S)
      ((Scheme.Modules.pullback (lineToBase S)).obj L) (graphSec L s₀ s₁)).subschemeι
    ((pencilZ L s₀ s₁ t gS).subschemeι ≫ lineSec gS t) (pencil_ker_le gS t L s₀ s₁)

theorem pencilToGraph_ι :
    pencilToGraph gS t L s₀ s₁ ≫ (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S)
      ((Scheme.Modules.pullback (lineToBase S)).obj L) (graphSec L s₀ s₁)).subschemeι =
    (pencilZ L s₀ s₁ t gS).subschemeι ≫ lineSec gS t :=
  IsClosedImmersion.lift_fac _ _ _

theorem isPullback_pencilToGraph :
    IsPullback (pencilToGraph gS t L s₀ s₁) (pencilZ L s₀ s₁ t gS).subschemeι
      (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S)
        ((Scheme.Modules.pullback (lineToBase S)).obj L) (graphSec L s₀ s₁)).subschemeι
      (lineSec gS t) := by
  refine (isPullback_of_isClosedImmersion _ _ _ _ (pencilToGraph_ι gS t L s₀ s₁).symm ?_).flip
  rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
  exact (zeroScheme_pencil_eq_comap gS t L s₀ s₁).symm

theorem isPullback_pencil_line :
    IsPullback (pencilToGraph gS t L s₀ s₁) ((pencilZ L s₀ s₁ t gS).subschemeι ≫ gS)
      (graphToLine L s₀ s₁ gS) (linePt t) :=
  (isPullback_pencilToGraph gS t L s₀ s₁).paste_vert (isPullback_lineSec gS t)

end Closed

theorem algebraMapΓ_comp {X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Spec (.of K)) (t : K) :
    algebraMapΓ (f ≫ g) t = f.appTop (algebraMapΓ g t) := by
  simp only [algebraMapΓ, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]

end KLOS.Lsim
end
