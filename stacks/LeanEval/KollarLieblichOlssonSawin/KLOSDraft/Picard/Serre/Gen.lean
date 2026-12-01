module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Vanish
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Basic

set_option maxSynthPendingDepth 3

/-!
# Generation off a closed set by sections vanishing on it

For `m ≫ 0`, the sections of `L^m` vanishing on a closed set `T` do not all vanish at any point off `T`
(Stacks 0FD5, transported along the comparison `tpow X L m ≅ tensorPowModule X L m`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace KLOS.Serre

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- Restriction commutes with morphisms of modules: if `s` restricts to zero then so does its
image. -/
theorem resSec_map_eq_zero {W : Scheme.{u}} (ι : W ⟶ X) {M N : X.Modules} (e : M ⟶ N)
    (s : Γ(M, ⊤)) (h : resSec ι M s = 0) : resSec ι N (e.app ⊤ s) = 0 := by
  have nat := Stacks.AlgebraicGeometry.PullbackUnit.pullback_map_pullbackSection ι e s
  have h' : Stacks.AlgebraicGeometry.PullbackUnit.pullbackSection ι M s = 0 := h
  rw [h'] at nat
  exact nat.symm.trans (by simp; rfl)

/-- **Generation off `T`** (Stacks 0FD5, generation half): for `m ≫ 0` and every point `x ∉ T`
some section of `L^m` vanishing on `T` does not vanish at `x`. -/
theorem exists_nv_of_mem_sectionsVanishingOn (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (T : Set X) (hT : IsClosed T) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ x : X, x ∉ T →
      ∃ κ ∈ sectionsVanishingOn f T hT (tpow X L m),
        x ∈ Stacks.Ample.nonvanishingLocus (tpow X L m) (show Γ(tpow X L m, ⊤) from κ) := by
  haveI : Stacks.Ample.IsInvertibleModule X L := inferInstanceAs
    (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L)
  have hL' : Stacks.Ample.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).mpr hL
  obtain ⟨n₀, hn₀⟩ := Stacks.SectionsVanishingOnSubscheme.exists_bound_generatesOffSupport
    k f (redIdeal T hT) L hL'
  refine ⟨n₀.toNat, fun m hm x hx => ?_⟩
  have hx' : x ∈ (redIdeal T hT).support.compl := by
    show x ∉ ((redIdeal T hT).support : Set X)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact hx
  have hgen := hn₀ (m : ℤ) (by omega) x hx'
  obtain ⟨⟨s, hs⟩, hxs⟩ := Stacks.StalkwiseGeneration.exists_mem_nvOpen_of_span_eq_top
    (Stacks.Ample.tensorPowModule X L (m : ℤ))
    (fun s : Stacks.SectionsVanishingOnSubscheme.vanishingSections k f (redIdeal T hT) L (m : ℤ) =>
      (show Γ(Stacks.Ample.tensorPowModule X L (m : ℤ), ⊤) from
        (s : Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L (m : ℤ))))) x hgen
  let e := Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X L (m : ℤ)
  let s' : Γ(Stacks.Ample.tensorPowModule X L (m : ℤ), ⊤) := s
  have hs0 : resSec (redIdeal T hT).subschemeι (Stacks.Ample.tensorPowModule X L (m : ℤ)) s' = 0 := by
    have h1 : Stacks.SectionsVanishingOnSubscheme.restrictionMap k f (redIdeal T hT)
        (Stacks.Ample.tensorPowModule X L (m : ℤ)) s = 0 := hs
    rw [← restrictionMap_apply_eq_resSec] at *
    exact h1
  refine ⟨(show Stacks.Bertini.globalSections k f (tpow X L m) from e.inv.app ⊤ s'), ?_, ?_⟩
  · rw [mem_sectionsVanishingOn_iff]
    exact resSec_map_eq_zero _ e.inv s' hs0
  · have := Stacks.Ample.nonvanishingLocus_congr e.symm s'
    exact this ▸ hxs

end KLOS.Serre

end
