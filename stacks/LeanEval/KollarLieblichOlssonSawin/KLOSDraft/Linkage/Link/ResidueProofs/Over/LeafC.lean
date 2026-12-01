module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.Common
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafCGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafCCount
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafCPts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafD
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafA

set_option maxSynthPendingDepth 3

/-!
# Leaves of `exists_curve_over_residue` (book 10.2.7, 10.2.8, 10.2.9, 10.2.3)

`K = κ(p)`, `X_K = X ×_k Spec K` (`Xres`), `P = {p̃, q̃} ⊂ X_K` the two closed points `range resSec`,
`range resPt`.  The curve `W` is a general complete intersection `⋂_{i<n-1} Z(s_i)` with
`s_i ∈ V_m(P) = H⁰(X_K, L'^m ⊗ I_P)`, `L'` ample on `X_K`.  Genericity statements:
* over `K` (Bertini through points `bertini_points_ci`, + `leaf_gammaK` below);
* over `k` for the `k`-vector space `V_m(P)^{n-1}` (a `K`-space, hence a `k`-space): `leaf_closedImm`
  (the Weil-restriction dimension count 10.2.7 + 10.2.8) and `isGeneral_restrict` (Weil descent of a
  `K`-open to a `k`-open).
-/

@[expose] public noncomputable section

open scoped CategoryTheory.Limits
open CategoryTheory.Limits (pullback)
open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Link.Res

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))



variable [IsIntegral X] [IsLocallyNoetherian X]

theorem resPr_of_mem_PPts (p q : X) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q) {x : Xres f p} (hx : x ∈ PPts f p q φ hφ) :
    resPr f p x = p ∨ resPr f p x = q := by
  rcases hx with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · left
    have h3 : (resSec f p ≫ resPr f p) c = p := by
      rw [show resSec f p ≫ resPr f p = X.fromSpecResidueField p from Limits.pullback.lift_fst _ _ _]; exact Scheme.fromSpecResidueField_apply _ _
    exact h3
  · right
    have h3 : (resPt f p q φ hφ ≫ resPr f p) c = q := by
      rw [show resPt f p q φ hφ ≫ resPr f p = X.fromSpecResidueField q from Limits.pullback.lift_fst _ _ _]; exact Scheme.fromSpecResidueField_apply _ _
    exact h3

theorem resPr_fst_eq_snd (p : X) (y : Ypair f p) :
    resPr f p (pullback.fst (resPr f p) (resPr f p) y) =
      resPr f p (pullback.snd (resPr f p) (resPr f p) y) := by
  show (pullback.fst (resPr f p) (resPr f p) ≫ resPr f p) y =
    (pullback.snd (resPr f p) (resPr f p) ≫ resPr f p) y
  rw [pullback.condition]

/-- **C (Weil-restriction dimension count; book 10.2.7 + 10.2.8, `n > 2 = 2 dim W`).**  For `L'` ample on
`X_K`, `m ≫ 0` and *`k`-general* `(s_i) ∈ V_m(P)^{n-1}` the reduced curve `W = ⋂ Z(s_i)` maps to `X` by a
closed immersion.  (Needs `hne`: if `q = p` and `φ ≠ id` the two points of `P` lie over `p`.) -/
theorem leaf_closedImm {n : ℕ} (hX : NPVar X k f) (hdim : topologicalKrullDim X = n) (hn : 3 ≤ n)
    (p q : X) (hp : IsClosed {p}) (hq : IsClosed {q}) (hpns : p ∈ nonsingularLocus X)
    (φ : X.residueField p ⟶ X.residueField q) (hφ : resHom f p ≫ φ = resHom f q)
    (hne : p ≠ q ∨ Set.range (resPt f p q φ hφ) = Set.range (resSec f p))
    (L' : (Xres f p).Modules) [IsInvertibleModule (Xres f p) L']
    (hL' : Scheme.Modules.IsAmple (Xres f p) L') :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → letI : Algebra k (KK p) := residueAlg f p;
      ∀ [FiniteDimensional (KK p) (VP (resG' f p) L'
          (Set.range (resSec f p) ∪ Set.range (resPt f p q φ hφ)) m)]
        [Module k (VP (resG' f p) L' (Set.range (resSec f p) ∪ Set.range (resPt f p q φ hφ)) m)]
        [IsScalarTower k (KK p) (VP (resG' f p) L'
          (Set.range (resSec f p) ∪ Set.range (resPt f p q φ hφ)) m)]
        [FiniteDimensional k (VP (resG' f p) L'
          (Set.range (resSec f p) ∪ Set.range (resPt f p q φ hφ)) m)],
      IsGeneral (k := k) (V := Fin (n - 1) → VP (resG' f p) L'
          (Set.range (resSec f p) ∪ Set.range (resPt f p q φ hφ)) m)
        (fun s => IsClosedImmersion (redSubι (tupleLocus (resG' f p) L' s) ≫ resPr f p)) := by
  classical
  haveI : CharZero k := hX.charZero
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  obtain ⟨hfin, hunr⟩ := specMap_resHom_props f p hp
  have hXK := npvar_Xres f hX p hp
  haveI := hXK.charZero
  haveI := hXK.isProper
  haveI := hXK.isIntegral
  haveI := hXK.isLocallyNoetherian
  obtain ⟨hPc, hPf, -⟩ := Xres_points f hX p q hp hq hpns φ hφ
  have hNf := fibreOffP_finite f p q hp φ hφ
  have hNc := fibreOffP_closed f p q hp hq φ hφ
  have hNP : Disjoint (fibreOffP f p q φ hφ) (PPts f p q φ hφ) :=
    Set.disjoint_left.2 fun x hx => hx.1
  obtain ⟨m₁, h1⟩ := BP.general_tuple_misses_points (resG' f p) L' hL' (PPts f p q φ hφ)
    (fibreOffP f p q φ hφ) hNf hNc hPf hPc hNP (n - 1) (by omega)
  obtain ⟨m₂, h2⟩ := leaf_pair_general f hX hdim hn p q hp hq hpns φ hφ L' hL'
  refine ⟨max m₁ m₂, fun m hm => ?_⟩
  intro _ _ _ _
  letI : Algebra k (KK p) := residueAlg f p
  haveI : Module.Finite k (KK p) := finite_residueField_of_closed (f := f) p hp
  have g1 := isGeneral_restrict (k := k) (h1 m (le_trans (le_max_left _ _) hm))
  have g2 := h2 m (le_trans (le_max_right _ _) hm)
  refine (g1.and g2).mono fun s ⟨hs1, hs2⟩ => ?_
  refine isClosedImmersion_redSub_of_offDiag f p _ (isClosed_iInter fun i =>
    (Stacks.Chow.zeroSchemeOfSection _ _ _).support.isClosed) ?_
  intro y hy1 hy2
  by_contra hyd
  have m1 : ∀ i, pullback.fst (resPr f p) (resPr f p) y ∈
      KLOS.Bertini.zeroLocus (tensorPowModule (Xres f p) L' m) (sec (s i)) :=
    fun i => Set.mem_iInter.1 hy1 i
  have m2 : ∀ i, pullback.snd (resPr f p) (resPr f p) y ∈
      KLOS.Bertini.zeroLocus (tensorPowModule (Xres f p) L' m) (sec (s i)) :=
    fun i => Set.mem_iInter.1 hy2 i
  by_cases a : pullback.fst (resPr f p) (resPr f p) y ∈ PPts f p q φ hφ
  · by_cases b : pullback.snd (resPr f p) (resPr f p) y ∈ PPts f p q φ hφ
    · exact hyd (pair_mem_P_diag f p q φ hφ hne y a b)
    · have hN : pullback.snd (resPr f p) (resPr f p) y ∈ fibreOffP f p q φ hφ := by
        refine ⟨b, ?_⟩
        rw [← resPr_fst_eq_snd]
        exact resPr_of_mem_PPts f p q φ hφ a
      obtain ⟨i, hi⟩ := hs1 _ hN
      exact hi (m2 i)
  · by_cases b : pullback.snd (resPr f p) (resPr f p) y ∈ PPts f p q φ hφ
    · have hN : pullback.fst (resPr f p) (resPr f p) y ∈ fibreOffP f p q φ hφ := by
        refine ⟨a, ?_⟩
        rw [resPr_fst_eq_snd]
        exact resPr_of_mem_PPts f p q φ hφ b
      obtain ⟨i, hi⟩ := hs1 _ hN
      exact hi (m1 i)
    · obtain ⟨i, hi | hi⟩ := hs2 y hyd a b
      · exact hi (m1 i)
      · exact hi (m2 i)

end KLOS.Link.Res

end
