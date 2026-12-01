module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.Common
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafEConn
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

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Link.Res

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))



/-- **E (book 10.2.3 for the curve `W`).**  For general `(s_i) ∈ V_m(P)^{n-1}` (general over `K`), global
functions on the curve `W` are `K`: evaluation at a `K`-rational point of `W` is bijective
(Bertini connectedness, Jouanolou / Hartshorne; cf. `Bertini/Conn`). -/
theorem leaf_gammaK {n : ℕ} (hX : NPVar X k f) (hdim : topologicalKrullDim X = n) (hn : 3 ≤ n)
    (p q : X) (hp : IsClosed {p}) (hq : IsClosed {q}) (hpns : p ∈ nonsingularLocus X)
    (φ : X.residueField p ⟶ X.residueField q) (hφ : resHom f p ≫ φ = resHom f q)
    (L' : (Xres f p).Modules) [IsInvertibleModule (Xres f p) L']
    (hL' : Scheme.Modules.IsAmple (Xres f p) L') :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
      ∀ [FiniteDimensional (KK p) (VP (resG' f p) L'
          (Set.range (resSec f p) ∪ Set.range (resPt f p q φ hφ)) m)],
      IsGeneral (k := KK p) (V := Fin (n - 1) → VP (resG' f p) L'
          (Set.range (resSec f p) ∪ Set.range (resPt f p q φ hφ)) m)
        (fun s => ∀ w : redSub (tupleLocus (resG' f p) L' s),
          redSubι (tupleLocus (resG' f p) L' s) w ∈ Set.range (resSec f p) →
            Function.Bijective ((redSub (tupleLocus (resG' f p) L' s)).Γevaluation w)) := by
  classical
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI : CharZero k := hX.charZero
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  have hXK := npvar_Xres f hX p hp
  haveI := hXK.charZero
  haveI := hXK.isProper
  haveI := hXK.isIntegral
  haveI := hXK.isLocallyNoetherian
  have hdimK : topologicalKrullDim (Xres f p) = n := (dim_Xres f hX p hp).trans hdim
  obtain ⟨hPc, hPf, p₀, hp₀, hp₀ns⟩ := Xres_points f hX p q hp hq hpns φ hφ
  set P : Set (Xres f p) := Set.range (resSec f p) ∪ Set.range (resPt f p q φ hφ) with hPdef
  have hp₀P : p₀ ∈ P := Or.inl hp₀
  have hc : n - 1 < n := by omega
  obtain ⟨m₁, h1⟩ := bertini_points_ci (resG' f p) L' hXK hdimK hL' P hPf hPc p₀ hp₀P hp₀ns
    (n - 1) hc
  refine ⟨max m₁ 1, fun m hm _ => ?_⟩
  have g1 := h1 m (le_trans (le_max_left _ _) hm)
  refine g1.mono ?_
  rintro s ⟨-, hPsub, hirr, hdimW, -⟩ w hw
  have hconn := geomConn_tupleLocus (resG' f p) L' hXK hdimK hL' P
    (le_trans (le_max_right _ _) hm) s (by omega) hdimW
  refine gammaK_of_geomConn (resG' f p) (tupleLocus (resG' f p) L' s) hconn
    (resSec f p) ?_ ?_ w hw
  · exact Limits.pullback.lift_snd _ _ _
  · exact fun x hx => hPsub (Or.inl hx)

end KLOS.Link.Res

end
