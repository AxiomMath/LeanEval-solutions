module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.PowersProofs.Def

set_option maxSynthPendingDepth 3

/-!
# Coordinates of `secPowAux` (helpers for `Powers.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Divisors Stacks.Ample
  Stacks.TensorSectionPower

universe u

namespace KLOS.Lsim.PowersProofs

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- A nowhere vanishing global section has coordinate `1` everywhere. -/
theorem coord_one_of_nonvanishing (N : X.Modules) [IsInvertibleModule X N] (σ : Γ(N, ⊤))
    (h : ∀ y, y ∈ nonvanishingLocus N σ) (y : X) :
    IsCoordinateAt N y (N.presheaf.germ ⊤ (genericPoint X) trivial σ) 1 := by
  obtain ⟨e, he⟩ := exists_stalkBasis N y
  have hb : IsStalkBasis N y (N.presheaf.germ ⊤ y trivial σ) :=
    isStalkBasis_of_notMem_maximalSmul he
      ((Stacks.NonvanishingLocusRestrict.mem_nonvanishingLocusOn_iff N ⊤ trivial).1
        (by rw [Stacks.NonvanishingLocusRestrict.nonvanishingLocusOn_top]; exact h y))
  refine ⟨_, hb, ?_⟩
  have := generic_germ_eq N σ (U := ⊤) (y := y) trivial 1 σ (by simp)
  rw [this, map_one, map_one, one_smul]

variable (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

theorem exists_coord_secPowAux (n : ℕ) (t : Γ(KLOS.tpow X L n, ⊤)) (k : ℕ) (y : X) :
    ∃ r : X.functionField,
      IsCoordinateAt (KLOS.tpow X L n) y
        ((KLOS.tpow X L n).presheaf.germ ⊤ (genericPoint X) trivial t) r ∧
      IsCoordinateAt (KLOS.tpow X L (n * k)) y
        ((KLOS.tpow X L (n * k)).presheaf.germ ⊤ (genericPoint X) trivial (secPowAux L n t k))
        (r ^ k) := by
  cases k with
  | zero =>
    obtain ⟨r, hr, -⟩ := exists_coord_secPow (KLOS.tpow X L n) t 0 y
    refine ⟨r, hr, ?_⟩
    rw [pow_zero]
    refine coord_one_of_nonvanishing (KLOS.tpow X L (n * 0)) (tpowZeroSec L) (fun z => ?_) y
    exact (Stacks.Models.nonvanishingLocus_unit_one X).ge (Set.mem_univ z)
  | succ j =>
    obtain ⟨r, hr, hr'⟩ := exists_coord_secPow (KLOS.tpow X L n) t j y
    refine ⟨r, hr, ?_⟩
    have := hr'.ofModuleIso (powIso L n j)
    have e : AlgebraicGeometry.stalkLinearEquiv _ _ (powIso L n j).hom (genericPoint X)
        ((powObj (KLOS.tpow X L n) j).presheaf.germ ⊤ (genericPoint X) trivial
          (Stacks.TensorSectionPower.secPow (KLOS.tpow X L n) t j)) =
        (KLOS.tpow X L (n * (j + 1))).presheaf.germ ⊤ (genericPoint X) trivial
          (secPowAux L n t (j + 1)) :=
      stalkLinearMap_germ _ _ (powIso L n j).hom ⊤ (genericPoint X) trivial _
    rw [e] at this
    exact this

end KLOS.Lsim.PowersProofs

end
