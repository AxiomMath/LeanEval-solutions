module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafD
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafE

set_option maxSynthPendingDepth 3

/-!
# `exists_curve_over_residue` (claim C1, book 10.2.9) from the leaves in `Over/Leaf*.lean`

`W = ⋂_{i < n-1} Z(s_i) ⊂ X_K` for `(s_i) ∈ V_m(P)^{n-1}` outside the union of three proper `k`-closed
sets: the Bertini conditions (general over `K`, descended to `k`: `isGeneral_restrict`), the closed
immersion condition (`leaf_closedImm`), and `K[W] = K` (`leaf_gammaK`, descended).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Link.Res

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- **C1** (difficulty: very hard; book 10.2.7 + 10.2.8 + 10.1.16 over `K = κ(p)` + 10.2.3). -/
theorem exists_curve_over_residue {n : ℕ} (hX : NPVar X k f) (hdim : topologicalKrullDim X = n)
    (hn : 3 ≤ n) (p q : X) (hp : IsClosed {p}) (hq : IsClosed {q})
    (hpns : p ∈ nonsingularLocus X) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q)
    (hne : p ≠ q ∨ Set.range (resPt f p q φ hφ) = Set.range (resSec f p)) :
    ∃ W : Set (Xres f p), IsClosed W ∧ IsIrreducible W ∧ topologicalKrullDim W = 1 ∧
      Set.range (resSec f p) ⊆ W ∧ Set.range (resPt f p q φ hφ) ⊆ W ∧
      IsClosedImmersion (redSubι W ≫ resPr f p) ∧
      ∃ w : redSub W, redSubι W w ∈ Set.range (resSec f p) ∧
        Function.Bijective ((redSub W).Γevaluation w) ∧
        IsRegularLocalRing ((redSub W).presheaf.stalk w) := by
  classical
  haveI : CharZero k := hX.charZero
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  have hXK := npvar_Xres f hX p hp
  haveI := hXK.charZero
  haveI := hXK.isProper
  haveI := hXK.isIntegral
  haveI := hXK.isLocallyNoetherian
  have hdimK : topologicalKrullDim (Xres f p) = n := (dim_Xres f hX p hp).trans hdim
  obtain ⟨hPc, hPf, p₀, hp₀, hp₀ns⟩ := Xres_points f hX p q hp hq hpns φ hφ
  obtain ⟨L', hinv, hL'⟩ := exists_ample_Xres f hX p hp
  set P : Set (Xres f p) := Set.range (resSec f p) ∪ Set.range (resPt f p q φ hφ) with hPdef
  have hp₀P : p₀ ∈ P := Or.inl hp₀
  have hc : n - 1 < n := by omega
  obtain ⟨m₁, h1⟩ := bertini_points_ci (resG' f p) L' hXK hdimK hL' P hPf hPc p₀ hp₀P hp₀ns
    (n - 1) hc
  obtain ⟨m₂, h2⟩ := leaf_closedImm f hX hdim hn p q hp hq hpns φ hφ hne L' hL'
  obtain ⟨m₃, h3⟩ := leaf_gammaK f hX hdim hn p q hp hq hpns φ hφ L' hL'
  set m : ℤ := max (max m₁ m₂) m₃ with hm
  haveI : FiniteDimensional (KK p) (VP (resG' f p) L' P m) :=
    finiteDimensional_vanishingSections (resG' f p) L' P m
  letI : Algebra k (KK p) := residueAlg f p
  haveI : Module.Finite k (KK p) := finite_residueField_of_closed (f := f) p hp
  letI : Module k (VP (resG' f p) L' P m) := Module.compHom _ (algebraMap k (KK p))
  haveI : IsScalarTower k (KK p) (VP (resG' f p) L' P m) :=
    IsScalarTower.of_algebraMap_smul (fun r x => rfl)
  haveI : FiniteDimensional k (VP (resG' f p) L' P m) := Module.Finite.trans (KK p) _
  have g1 := h1 m (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_of_eq hm.symm))
  have g2 := h2 m (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_of_eq hm.symm))
  have g3 := h3 m (le_trans (le_max_right _ _) (le_of_eq hm.symm))
  have g1k := isGeneral_restrict (k := k) g1
  have g3k := isGeneral_restrict (k := k) g3
  obtain ⟨s, ⟨⟨H, hH⟩, hPsub, hirr, hdimW, w, hw, hreg⟩, hcl, hbij⟩ := (g1k.and (g2.and g3k)).exists
  refine ⟨tupleLocus (resG' f p) L' s, ?_, hirr, ?_, ?_, ?_, hcl, w, ?_, hbij w ?_, hreg⟩
  · exact isClosed_iInter fun i => (Stacks.Chow.zeroSchemeOfSection _ _ _).support.isClosed
  · rw [hdimW]; norm_cast; omega
  · exact fun x hx => hPsub (Or.inl hx)
  · exact fun x hx => hPsub (Or.inr hx)
  · rw [hw]; exact hp₀
  · rw [hw]; exact hp₀

end KLOS.Link.Res

end
