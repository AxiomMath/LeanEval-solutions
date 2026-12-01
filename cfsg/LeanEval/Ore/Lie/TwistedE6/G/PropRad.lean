module

public import LeanEval.Ore.Lie.TwistedE6.G.PropEnd2
public import LeanEval.Ore.Lie.F4.GaussLevi
public import CFSG.LieType.Chevalley.PinnedBridge

/-!
# ²E₆ item I3(C), layer 1: the twisted radical `Rad j` maps into the untwisted radical of the
representative simple root (so that the untwisted entry calculus applies).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Isogeny
  CFSG.TauCetiBridge.BigCell CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Steinberg.Minuscule.MinData.Valid CFSG.LieType.Steinberg.Adjoint

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- a representative `E₆` simple root of the relative simple root `j` (`orbitMap (repE6 j) = 3 - j`) -/
@[expose] def repE6 : Fin (Tag.rank .F4) → Fin (Tag.rank .E6)
  | ⟨0, _⟩ => nd 0
  | ⟨1, _⟩ => nd 2
  | ⟨2, _⟩ => nd 3
  | ⟨3, _⟩ => nd 1

/-- the adjoint `E₆` matrix of an element of the minimal group -/
@[expose] def psiM (k : Type) [Field k] [Finite k] : e6Data_valid.minGroup k →* ModGL Tag.E6 k :=
  (adjointGroup Tag.E6 k).subtype.comp (e6Isogeny k)

theorem e6Isogeny_xm_coe_eltUnit' {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) (c : k) :
    ((e6Isogeny k (e6Data_valid.xm k γ c) : ↥(adjointGroup .E6 k)) : ModGL .E6 k) =
      (rootOperatorFamily .E6).eltUnit k ⟨γ, hγ⟩
        ((relSignOr (rootOperatorFamily .E6) e6AdjData_valid γ : k) * c) := by
  rw [e6Isogeny_xm k hγ c, yPar, xPar_of_isRoot hγ]
  rfl

theorem psiM_xm_mem {α : Fin (Tag.rank .E6) → ℤ} (hα : IsRoot .E6 α)
    {S : Set (Fin (Tag.rank .E6) → ℤ)} (hS : α ∈ S) (c : k) :
    psiM k (e6Data_valid.xm k α c) ∈ rootSpan Tag.E6 k S := by
  obtain ⟨r, hr⟩ : ∃ r : k, ((e6Isogeny k (e6Data_valid.xm k α c) : adjointGroup Tag.E6 k) :
      ModGL Tag.E6 k) = (rootOperatorFamily Tag.E6).eltUnit k ⟨α, hα⟩ r :=
    ⟨_, e6Isogeny_xm_coe_eltUnit' hα c⟩
  have h1 := (rootOperatorFamily Tag.E6).pinnedX_eq_eltUnit k hα
    (((rootOperatorFamily Tag.E6).pinnedFamilySign α : k) * r)
  rw [← mul_assoc, (rootOperatorFamily Tag.E6).pinnedFamilySign_mul_self k α, one_mul] at h1
  change ((e6Isogeny k (e6Data_valid.xm k α c) : adjointGroup Tag.E6 k) : ModGL Tag.E6 k) ∈ _
  rw [hr, ← h1]
  exact pinnedX_mem_rootSpan hS _

end CFSG.LeanEval.Ore.TwistedE6Core
