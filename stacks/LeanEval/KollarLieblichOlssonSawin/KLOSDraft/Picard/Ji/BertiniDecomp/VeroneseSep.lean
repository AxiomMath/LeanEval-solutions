module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.VeroneseNv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanSep

set_option maxSynthPendingDepth 3

/-!
# The Veronese system separates a closed point from the other points

For `k` algebraically closed and `X` locally of finite type over `k`: if `V ⊇ Veronese s d` with
`s` a closed embedding, `x` a closed point and `y ≠ x`, then some member of `V` vanishes at `x` but
not at `y`.  The member is `(s_j - c s_i) · s_m^{d-1}`, a linear combination of two monomials.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample

universe u

namespace KLOS.Ji

open Stacks.TensorPowers (natTensorPow)
open Stacks.AlgebraicGeometry.ProjChartFromRatios (mulSections)

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} {L₀ : X.Modules} [IsInvertibleModule X L₀]

/-- Multiplication `mulSec` is a morphism of modules in the second variable. -/
theorem mulSec_eq_app {a b c : ℤ} (h : a + b = c) (u : Γ(tensorPowModule X L₀ a, ⊤))
    (v : Γ(tensorPowModule X L₀ b, ⊤)) :
    mulSec h u v =
      ((Stacks.TensorSectionNonvanishing.mulLeft
        (Stacks.ProductFamilyTwist.unitOfSection (tensorPowModule X L₀ a) u)
        (tensorPowModule X L₀ b)) ≫ (Stacks.AmpleEventualGeneration.tensorPowAdd h).hom).app ⊤ v := by
  unfold mulSec
  rw [Stacks.SectionsVanishingOnSubscheme.prodSection_eq_mulLeft_app]
  rfl

/-- `mulSec` is additive-linear in the second variable (over `Γ(X, 𝒪_X)`). -/
theorem mulSec_sub_smul {a b c : ℤ} (h : a + b = c) (u : Γ(tensorPowModule X L₀ a, ⊤))
    (v w : Γ(tensorPowModule X L₀ b, ⊤)) (r : Γ(X, ⊤)) :
    mulSec h u (v - r • w) = mulSec h u v - r • mulSec h u w := by
  rw [mulSec_eq_app, mulSec_eq_app, mulSec_eq_app, map_sub, Scheme.Modules.Hom.app_smul]

open KLOS.Bertini

/-- The nonvanishing locus of `t · a` is the intersection of those of `t` and `a`. -/
theorem nonvanishingLocus_mulSec_one (e : ℕ) (t : Γ(tensorPowModule X L₀ (e : ℤ), ⊤))
    (a : Γ(L₀, ⊤)) :
    nonvanishingLocus (tensorPowModule X L₀ ((e + 1 : ℕ) : ℤ))
      (mulSec (a := (e : ℤ)) (b := 1) (c := ((e + 1 : ℕ) : ℤ)) (by push_cast; rfl) t
        ((tensorPowModuleOneIso X L₀).inv.app ⊤ a)) =
      (nonvanishingLocus (tensorPowModule X L₀ (e : ℤ)) t : Set X) ∩ nonvanishingLocus L₀ a := by
  have h1 := AlgebraicGeometry.Cube.nonvanishingLocus_hom_app_top_of_iso
    (tensorPowModuleOneIso X L₀).symm a
  have e' := CIA.mulSec_eq_mulSections L₀ e 1 t ((tensorPowModuleOneIso X L₀).inv.app ⊤ a)
  have hn := Stacks.AlgebraicGeometry.ProjChartFromRatios.nonvanishingOpen_mulSections
    (L := L₀) (n := e) (m := 1) t ((tensorPowModuleOneIso X L₀).inv.app ⊤ a)
  rw [Set.ext_iff] at h1
  ext z
  constructor
  · intro hz
    rw [e'] at hz
    have hz2 : z ∈ Stacks.NonvanishingOpen.nonvanishingOpen X (natTensorPow L₀ (e + 1))
        (mulSections L₀ t ((tensorPowModuleOneIso X L₀).inv.app ⊤ a)) := hz
    rw [hn] at hz2
    exact ⟨hz2.1, (h1 z).1 hz2.2⟩
  · rintro ⟨h2, h3⟩
    rw [e']
    have : z ∈ Stacks.NonvanishingOpen.nonvanishingOpen X (natTensorPow L₀ (e + 1))
        (mulSections L₀ t ((tensorPowModuleOneIso X L₀).inv.app ⊤ a)) := by
      rw [hn]
      exact ⟨h2, (h1 z).2 h3⟩
    exact this

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- **The Veronese system separates a closed point from the other points.**  If `V ⊇ Veronese s d`
(`s` a closed embedding), `d ≥ 2`, `k` algebraically closed, `x` a closed point and `y ≠ x`, some
member of `V` vanishes at `x` but not at `y`: namely `(s_j - c s_i) · s_m^{d-1}`. -/
theorem ContainsVeronese.exists_mem_zeroLocus_not_mem [IsAlgClosed k] [LocallyOfFiniteType f]
    {d : ℕ} {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))}
    (h : ContainsVeronese f L₀ d V) (hd : 2 ≤ d) {x : X} (hx : IsClosed ({x} : Set X)) {y : X}
    (hy : y ≠ x) :
    ∃ w : Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ)), w ∈ V ∧
      x ∈ KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ)) (w : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) ∧
      y ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ)) (w : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) := by
  obtain ⟨N, s, hs, hci, hV⟩ := h
  obtain ⟨i, j, c, hxi, hjet, hyz⟩ := Tan.exists_jetOne_sections s hs hci hx hy
  obtain ⟨m, hm⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks s hs y
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨t, ht, hyt⟩ := exists_monomial_nonvanishing s m y hm e (by omega)
  set A : Γ(L₀, ⊤) := ((Tan.ofSec f L₀ (s j) - c • Tan.ofSec f L₀ (s i) :
    Stacks.Bertini.globalSections k f L₀) : Γ(L₀, ⊤)) with hA
  let oneInv : Γ(L₀, ⊤) → Γ(tensorPowModule X L₀ ((1 : ℕ) : ℤ), ⊤) := fun a =>
    (tensorPowModuleOneIso X L₀).inv.app ⊤ a
  have pf : (e : ℤ) + 1 = ((e + 1 : ℕ) : ℤ) := by push_cast; rfl
  have hj : mulSec (a := (e : ℤ)) (b := 1) (c := ((e + 1 : ℕ) : ℤ)) pf t
      ((tensorPowModuleOneIso X L₀).inv.app ⊤ (s j)) ∈ V := by
    refine hV (Submodule.subset_span ⟨_, IsMonomial.mul ht j, rfl⟩)
  have hi : mulSec (a := (e : ℤ)) (b := 1) (c := ((e + 1 : ℕ) : ℤ)) pf t
      ((tensorPowModuleOneIso X L₀).inv.app ⊤ (s i)) ∈ V :=
    hV (Submodule.subset_span ⟨_, IsMonomial.mul ht i, rfl⟩)
  let r : Γ(X, ⊤) := Stacks.Bertini.baseRingHom k f c
  have key : mulSec (a := (e : ℤ)) (b := 1) (c := ((e + 1 : ℕ) : ℤ)) pf t
      ((tensorPowModuleOneIso X L₀).inv.app ⊤ A) =
      mulSec (a := (e : ℤ)) (b := 1) (c := ((e + 1 : ℕ) : ℤ)) pf t
        ((tensorPowModuleOneIso X L₀).inv.app ⊤ (s j)) -
      r •
        mulSec (a := (e : ℤ)) (b := 1) (c := ((e + 1 : ℕ) : ℤ)) pf t
          ((tensorPowModuleOneIso X L₀).inv.app ⊤ (s i)) := by
    have hA' : A = s j - r • s i := rfl
    rw [hA', map_sub, Scheme.Modules.Hom.app_smul, mulSec_sub_smul]
  have hnv := nonvanishingLocus_mulSec_one e t A
  refine ⟨(mulSec (a := (e : ℤ)) (b := 1) (c := ((e + 1 : ℕ) : ℤ)) pf t
      ((tensorPowModuleOneIso X L₀).inv.app ⊤ A) :
        Stacks.Bertini.globalSections k f (tensorPowModule X L₀ ((e + 1 : ℕ) : ℤ))),
    ?_, ?_, ?_⟩
  · rw [key]
    exact Submodule.sub_mem _ hj (Submodule.smul_mem V c hi)
  · show x ∈ KLOS.Bertini.zeroLocus _ (mulSec (a := (e : ℤ)) (b := 1) (c := ((e + 1 : ℕ) : ℤ)) pf t
      ((tensorPowModuleOneIso X L₀).inv.app ⊤ A))
    have hxA : x ∈ KLOS.Bertini.zeroLocus L₀ A := (Tan.zeroLocus_iff_germ_mem x A).2 hjet
    rw [Bertini.Jouanolou.PencilProofs.zeroLocus_eq_compl] at hxA ⊢
    rw [Set.mem_compl_iff, hnv]
    exact fun hh => hxA hh.2
  · show y ∉ KLOS.Bertini.zeroLocus _ (mulSec (a := (e : ℤ)) (b := 1) (c := ((e + 1 : ℕ) : ℤ)) pf t
      ((tensorPowModuleOneIso X L₀).inv.app ⊤ A))
    rw [Bertini.Jouanolou.PencilProofs.zeroLocus_eq_compl] at hyz ⊢
    rw [Set.mem_compl_iff, not_not, hnv]
    exact ⟨hyt, by simpa using hyz⟩

end KLOS.Ji

end
