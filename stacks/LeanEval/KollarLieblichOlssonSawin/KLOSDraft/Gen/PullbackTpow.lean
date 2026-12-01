module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Tpow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Gen.PullbackSecMul

set_option maxSynthPendingDepth 3

/-!
# Sections of the pullback of `L^m` as sections of `(ι^* L)^m` (general bridge)

For `ι : T ⟶ X` and `L` invertible on `X`, the sections `Γ(T, ι^*(L^m))` are identified with the
sections `Γ(T, (ι^* L)^{⊗ m})` of the Stacks tensor power `tpow T (ι^*L) m` used by L-sim's Layer A,
compatibly with the `Γ(T, 𝒪)`-action and nonvanishing loci.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Gen

variable {T X : Scheme.{u}} (ι : T ⟶ X) (L : X.Modules) [IsInvertibleModule X L]

/-- The isomorphism `ι^*(L^m) ≅ (ι^* L)^m` of integral tensor powers. -/
def pullbackPowIso (m : ℕ) :
    (Scheme.Modules.pullback ι).obj (tensorPowModule X L (m : ℤ)) ≅
      tensorPowModule T ((Scheme.Modules.pullback ι).obj L) (m : ℤ) :=
  Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι L m

/-- Sections of `ι^*(L^m)` as sections of `tpow T (ι^*L) m`. -/
def toTpow (m : ℕ) (a : Γ((Scheme.Modules.pullback ι).obj (tensorPowModule X L (m : ℤ)), ⊤)) :
    Γ(KLOS.tpow T ((Scheme.Modules.pullback ι).obj L) m, ⊤) :=
  (tpowIso ((Scheme.Modules.pullback ι).obj L) m).inv.app ⊤ ((pullbackPowIso ι L m).hom.app ⊤ a)

theorem toTpow_smul (m : ℕ) (c : Γ(T, ⊤))
    (a : Γ((Scheme.Modules.pullback ι).obj (tensorPowModule X L (m : ℤ)), ⊤)) :
    toTpow ι L m (c • a) = c • toTpow ι L m a := by
  unfold toTpow
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]

theorem toTpow_injective (m : ℕ) : Function.Injective (toTpow ι L m) := by
  intro a b h
  unfold toTpow at h
  have h1 := congrArg (fun z => (tpowIso ((Scheme.Modules.pullback ι).obj L) m).hom.app ⊤ z) h
  simp only [app_inv_hom_id_top'] at h1
  have h2 := congrArg (fun z => (pullbackPowIso ι L m).inv.app ⊤ z) h1
  simpa only [app_hom_inv_id_top] using h2

theorem nonvanishingLocus_toTpow (m : ℕ)
    (a : Γ((Scheme.Modules.pullback ι).obj (tensorPowModule X L (m : ℤ)), ⊤)) :
    nonvanishingLocus _ (toTpow ι L m a) = nonvanishingLocus _ a := by
  unfold toTpow
  have h1 := nonvanishingLocus_congr (tpowIso ((Scheme.Modules.pullback ι).obj L) m).symm
    ((pullbackPowIso ι L m).hom.app ⊤ a)
  exact h1.trans (nonvanishingLocus_congr (pullbackPowIso ι L m) a)

theorem toTpow_surjective (m : ℕ) : Function.Surjective (toTpow ι L m) := by
  intro b
  refine ⟨(pullbackPowIso ι L m).inv.app ⊤ ((tpowIso ((Scheme.Modules.pullback ι).obj L) m).hom.app ⊤ b), ?_⟩
  unfold toTpow
  rw [app_inv_hom_id_top', app_hom_inv_id_top]

theorem nonvanishingLocus_cmp (m : ℕ)
    (a : Γ((Scheme.Modules.pullback ι).obj (tensorPowModule X L (m : ℤ)), ⊤)) :
    nonvanishingLocus _ (cmp ι L m a) = nonvanishingLocus _ a := by
  unfold cmp
  have h1 := nonvanishingLocus_congr (Stacks.AlgebraicGeometry.ProjChartRatioPullback.pullbackNatTensorPowIso ι L m).symm
    (((Scheme.Modules.pullback ι).map (KLOS.Link.LP.natPowIso L m).inv).app ⊤ a)
  have h2 := nonvanishingLocus_congr ((Scheme.Modules.pullback ι).mapIso
    (KLOS.Link.LP.natPowIso L m).symm) a
  exact h1.trans h2

end KLOS.Gen

end
