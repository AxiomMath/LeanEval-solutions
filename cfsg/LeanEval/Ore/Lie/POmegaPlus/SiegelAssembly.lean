module

public import LeanEval.Ore.Lie.POmegaPlus.SiegelStep
public import LeanEval.Ore.Lie.POmegaPlus.SiegelExists
public import LeanEval.Ore.Lie.POmegaPlus.SiegelLev
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Assembly: from the Siegel decomposition to Ore for `PΩ⁺_{2n}(K)`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

/-- The Siegel decomposition property (R3). -/
@[expose] def SiegelDecomp (n : ℕ) (K : Type) [Field K] : Prop :=
  ∀ g : GL (Fin n ⊕ Fin n) K, g ∈ StatedOmega (StatedQuadPlus n K) →
    g ∉ StatedScalars (Fin n ⊕ Fin n) K →
    ∃ s : GL (Fin n) K, SiegelRegular s ∧ levGL s ∈ StatedOmega (StatedQuadPlus n K) ∧
    ∃ c ∈ isoGrp (StatedQuadPlus n K), ∃ t : GL (Fin n) K,
      levGL t ∈ StatedOmega (StatedQuadPlus n K) ∧
      ∃ B C : Matrix (Fin n) (Fin n) K, Alt B ∧ Alt C ∧
        c * g * c⁻¹ = lowGL C * levGL (s * (t * s⁻¹ * t⁻¹)) * upGL B

/-- Assembly: a Siegel decomposition `SiegelDecomp n K` of the split orthogonal group yields Ore's conjecture for `PΩ⁺_{2n}(K)`. -/
theorem ore_POmegaPlus_of_decomp (n : ℕ) (K : Type) [Field K] [Finite K] (hd : SiegelDecomp n K) :
    commutatorSet (StatedProj (StatedOmega (StatedQuadPlus n K))) = Set.univ := by
  refine Set.eq_univ_of_forall fun q => ?_
  induction q using QuotientGroup.induction_on with | H g => ?_
  by_cases hgZ : (g : GL (Fin n ⊕ Fin n) K) ∈ StatedScalars (Fin n ⊕ Fin n) K
  · have : (QuotientGroup.mk g : StatedProj (StatedOmega (StatedQuadPlus n K))) = 1 :=
      (QuotientGroup.eq_one_iff g).2 hgZ
    rw [this]; exact ⟨1, 1, by simp [commutatorElement_def]⟩
  obtain ⟨s, hs, hsΩ, c, hc, t, htΩ, B, C, hB, hC, e⟩ := hd g g.2 hgZ
  obtain ⟨a, ha, b, hb, hab⟩ := siegel_eg_step s t hs hsΩ htΩ B C hB hC
  have hc' : c⁻¹ ∈ isoGrp (StatedQuadPlus n K) := Subgroup.inv_mem _ hc
  have ha' : c⁻¹ * a * c ∈ StatedOmega (StatedQuadPlus n K) := by
    simpa using conj_mem_statedOmega (StatedQuadPlus n K) hc' ha
  have hb' : c⁻¹ * b * c ∈ StatedOmega (StatedQuadPlus n K) := by
    simpa using conj_mem_statedOmega (StatedQuadPlus n K) hc' hb
  refine ⟨QuotientGroup.mk ⟨_, ha'⟩, QuotientGroup.mk ⟨_, hb'⟩, ?_⟩
  have key : (g : GL (Fin n ⊕ Fin n) K) =
      (c⁻¹ * a * c) * (c⁻¹ * b * c) * (c⁻¹ * a * c)⁻¹ * (c⁻¹ * b * c)⁻¹ := by
    have h0 : a * b * a⁻¹ * b⁻¹ = c * (g : GL (Fin n ⊕ Fin n) K) * c⁻¹ := hab.symm.trans e.symm
    have h1 : (g : GL (Fin n ⊕ Fin n) K) = c⁻¹ * (a * b * a⁻¹ * b⁻¹) * c := by
      rw [h0]; group
    rw [h1]; group
  rw [commutatorElement_def, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  exact Subtype.ext key.symm

end CFSG.LeanEval.Ore
