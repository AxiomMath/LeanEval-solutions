module

public import LeanEval.Ore.Lie.TwistedE6.G.PropCoord
public import LeanEval.Ore.Lie.TwistedE6.G.PropPoly
public import LeanEval.Ore.Lie.GaussAbstract.PropAbsS

/-!
# ²E₆ item I3(C): shared helpers for the edge instances
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.TauCetiBridge.BigCell CFSG.ClassicalInvolution.ModelFacts
  CFSG.LeanEval.Ore.GaussAbstract Polynomial

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- the inclusion of the fixed subfield -/
@[expose] def subF (θ : k →+* k) : ↥(fixedFieldE6 θ) →+* k := (fixedFieldE6 θ).subtype

theorem natMat_mul_units (a b : ModGL Tag.E6 k) :
    natMat Tag.E6 k ((a * b : ModGL Tag.E6 k) : Module.End k (RootModule Tag.E6 k)) =
      natMat Tag.E6 k (a : Module.End k (RootModule Tag.E6 k)) *
        natMat Tag.E6 k (b : Module.End k (RootModule Tag.E6 k)) := by
  rw [Units.val_mul, map_mul]

/-- a nonzero polynomial of degree `≤ 1` has at most one root in the fixed subfield -/
theorem bad_of_poly_fixed (R : k[X]) (hR : R ≠ 0) (hd : R.natDegree ≤ 1) :
    ∃ B : Finset (fixedFieldE6 θ), B.card ≤ 1 ∧ ∀ w ∉ B, R.eval (w : k) ≠ 0 := by
  classical
  haveI : Fintype (fixedFieldE6 θ) := Fintype.ofFinite _
  refine ⟨Finset.univ.filter fun w : fixedFieldE6 θ => R.eval (w : k) = 0, ?_, fun w hw => ?_⟩
  · calc _ ≤ R.roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun w : fixedFieldE6 θ => (w : k)) (fun w hw => ?_) ?_
          · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
            simp [Multiset.mem_toFinset, mem_roots hR, hw]
          · intro a _ b _ h; exact Subtype.ext h
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := card_roots' R
      _ ≤ 1 := hd
  · simpa using hw

end CFSG.LeanEval.Ore.TwistedE6Core
