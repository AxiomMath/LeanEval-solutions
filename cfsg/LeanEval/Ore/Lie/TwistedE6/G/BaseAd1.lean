module

public import LeanEval.Ore.Lie.TwistedE6.G.BaseAd0
public import LeanEval.Ore.Lie.TwistedE6.G.Base3
public import CFSG.LieType.Chevalley.RootIdealNormality
public import CFSG.LieType.Steinberg.TwistedE6.Local
public import CFSG.LieType.Chevalley.EvenOddCentralizerRadicalOpposite
public import CFSG.LieType.Chevalley.ParabolicRootFactorData

/-!
# ²E₆ base case (I3-base, adjoint route), layer Ad1: twisted radicals map into the adjoint radicals
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Isogeny
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.TauCetiBridge.BigCell
  CFSG.LeanEval.Ore.Chev

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- the isogeny sends `E₆` root groups into the adjoint root subgroups -/
theorem isogeny_rootGroup_mem {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ)
    {g : e6Data_valid.minGroup k} (hg : g ∈ e6Data_valid.rootGroup k γ) :
    (e6IsogenyT k g).1 ∈ rootSubgroup .E6 k γ := by
  obtain ⟨c, rfl⟩ := (e6Data_valid.mem_rootGroup k).1 hg
  change (e6Isogeny k (e6Data_valid.xm k γ c)).1 ∈ _
  rw [e6Isogeny_xm k hγ c, yPar, Adjoint.xPar_of_isRoot hγ, rootSubgroup_eq_ringRootSubgroup k hγ,
    RootOperatorFamily.mem_ringRootSubgroup]
  exact ⟨_, rfl⟩

/-- the isogeny followed by the coercion to `ModGL E₆` -/
@[expose] def adjPsi (k : Type) [Field k] [Finite k] : e6Data_valid.minGroup k →* ModGL .E6 k :=
  (adjointGroup TwistTag.E6.tag k).subtype.comp (e6IsogenyT k)

/-- twisted root groups over a predicate land in the adjoint root span over the corresponding `E₆` roots -/
theorem image_mem_rootSpan (Q : (Fin (Tag.rank .F4) → ℤ) → Prop) (S : Set (Fin (Tag.rank .E6) → ℤ))
    (hS : ∀ γ, IsRoot .E6 γ → Q (proj γ) → γ ∈ S) {U : fixedGroup k θ}
    (hU : U ∈ ⨆ β ∈ {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧ Q β}, twistedRootGroup k θ β) :
    adjPsi k (U : e6Data_valid.minGroup k) ∈ rootSpan .E6 k S := by
  have h := iSup_twistedRootGroup_le_Q θ Q hU
  rw [Subgroup.mem_comap] at h
  have key : (⨆ γ ∈ {γ : Fin (Tag.rank .E6) → ℤ | IsRoot .E6 γ ∧ Q (proj γ)},
      e6Data_valid.rootGroup k γ) ≤ (rootSpan .E6 k S).comap (adjPsi k) := by
    refine iSup₂_le fun γ hγ g hg => ?_
    rw [Subgroup.mem_comap]
    exact (le_iSup₂_of_le γ (hS γ hγ.1 hγ.2) le_rfl : rootSubgroup .E6 k γ ≤ rootSpan .E6 k S)
      (isogeny_rootGroup_mem hγ.1 hg)
  exact key h

end CFSG.LeanEval.Ore.TwistedE6Core
