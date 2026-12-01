module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.AGLink
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.BridgeConv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External

set_option maxSynthPendingDepth 3

/-!
# Ample `ℚ`-Cartier prime divisors give ample sections (bridge, `⇒` direction)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Divisors Classical

universe u

namespace KLOS.Lsim

section
variable {X : Scheme.{u}} (L : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- `L ≅ L^{⊗ 1}`. -/
def tpowOneIso : L ≅ tpow X L 1 :=
  (Stacks.SheafOfModules.Invertible.tensorPowerOneIso X.presheaf
    (structureSheafRing X.toRingedSpace).property L).symm

theorem zeroSetOf_tpowOne (t : Γ(L, ⊤)) :
    zeroSetOf (tpow X L 1) ((tpowOneIso L).hom.app ⊤ t) = zeroSetOf L t := by
  unfold zeroSetOf
  rw [Stacks.Ample.nonvanishingLocus_congr (tpowOneIso L) t]
end

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem exists_ample_section_of_isAmpleDiv_aux (hX : NPVar X k f) [IsIntegral X]
    [IsLocallyNoetherian X] (x : CodimOne X) (h : IsAmpleDiv (primeDiv x)) :
    ∃ (L : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L),
      Scheme.Modules.IsAmple X L ∧ ∃ m : ℕ, 1 ≤ m ∧ ∃ s : Γ(tpow X L m, ⊤),
        zeroSetOf (tpow X L m) s = closure {x.1} := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  obtain ⟨L, hinv, m, hm, hcl⟩ := exists_hasDivClass hX h
  refine ⟨L, hinv, isAmple_of_hasDivClass hX h L m hm hcl, 1, le_rfl, ?_⟩
  have hD : 0 ≤ m • primeDiv x := by
    intro y
    exact nsmul_nonneg (by
      by_cases hy : y = x
      · subst hy; simp [primeDiv]
      · simp [primeDiv, Pi.single_eq_of_ne hy]) m |>.trans_eq' rfl
  obtain ⟨t, ht0, hord⟩ := exists_section_of_hasDivClass (m • primeDiv x) hD hcl
  refine ⟨(tpowOneIso L).hom.app ⊤ t, ?_⟩
  rw [zeroSetOf_tpowOne, zeroSetOf_eq_iUnion ht0]
  have hset : {y : CodimOne X | y.1 ∈ zeroSetOf L t} = {x} := by
    ext y
    rw [Set.mem_setOf_eq, ← ordAt_pos_iff_mem_zeroSetOf ht0 y, hord y, Set.mem_singleton_iff]
    by_cases hy : y = x
    · subst hy
      have : (primeDiv y) y = 1 := by simp [primeDiv]
      simp [this]
      omega
    · have : (primeDiv x) y = 0 := by simp [primeDiv, Pi.single_eq_of_ne hy]
      simp [this, hy]
  simp [hset]

end KLOS.Lsim

end
