module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.Common
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafCGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafC3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.C1Aux

set_option maxSynthPendingDepth 3

/-!
# Leaf C: the three proved sublemmas behind `leaf_closedImm` (book 10.2.7 + 10.2.8)

Notation: `T = X_K`, `π = resPr : T → X`, `Y = T ×_X T` (`Ypair`), `δ : T → Y` the diagonal
(an open and closed immersion, `π` being finite and unramified), `P = {p̃, q̃}`.
By `isClosedImmersion_redSub_of_offDiag` (sublemma A) the leaf reduces to the set-theoretic
statement "for general `s`, `fst y, snd y ∈ ⋂ Z(s_i) ⇒ y ∈ δ(T)`".  Points `y ∈ Y ∖ δ(T)`
split as follows.
* `fst y ∈ P`, `snd y ∈ P`: impossible (`pair_mem_P_diag`, uses `hne`).
* exactly one of `fst y, snd y` in `P`: the other lies in the finite set `N` of closed points of
  `π⁻¹{p,q} ∖ P` (`fibre_off_P`), which a `K`-general tuple misses (`general_tuple_misses_points`).
* neither in `P`: the dimension count `leaf_pair_general` (10.2.7 + 10.2.8; `n > 2`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme
open scoped CategoryTheory.Limits
open CategoryTheory.Limits (pullback)

universe u

namespace KLOS.Link.Res

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- `T ×_X T` for `T = X_K`. -/
abbrev Ypair (p : X) : Scheme.{u} := Limits.pullback (resPr f p) (resPr f p)

/-- The set `P = {p̃, q̃} ⊂ X_K`. -/
abbrev PPts (p q : X) (φ : X.residueField p ⟶ X.residueField q) (hφ : resHom f p ≫ φ = resHom f q) :
    Set (Xres f p) := Set.range (resSec f p) ∪ Set.range (resPt f p q φ hφ)

/-- The finite set of points of `X_K` over `p` or `q` which are not in `P`. -/
def fibreOffP (p q : X) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q) : Set (Xres f p) :=
  {x | x ∉ PPts f p q φ hφ ∧ (resPr f p x = p ∨ resPr f p x = q)}

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- **C1.**  If both `fst y` and `snd y` lie in `P` (and `hne`), then `y` is on the diagonal.
Proof: `fst y = snd y = x` (only `p̃ ↦ p`, `q̃ ↦ q` and `hne` rules out `p = q`, `p̃ ≠ q̃`); both
points `p̃`, `q̃` of `X_K` have residue field equal to that of the image point in `X`, so the two
maps `Spec κ(y) → X_K` induced by the projections agree (same point, same residue map on
`κ(π x) ≅ κ(x)`), hence factor through the diagonal. -/
theorem pair_mem_P_diag (p q : X) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q)
    (hne : p ≠ q ∨ Set.range (resPt f p q φ hφ) = Set.range (resSec f p))
    (y : Ypair f p) (h1 : pullback.fst (resPr f p) (resPr f p) y ∈ PPts f p q φ hφ)
    (h2 : pullback.snd (resPr f p) (resPr f p) y ∈ PPts f p q φ hφ) :
    y ∈ Set.range (pullback.diagonal (resPr f p)) := by
  have hsec : resSec f p ≫ resPr f p = X.fromSpecResidueField p :=
    pullback.lift_fst _ _ _
  have hpt : resPt f p q φ hφ ≫ resPr f p = X.fromSpecResidueField q :=
    pullback.lift_fst _ _ _
  haveI : IsPreimmersion (resSec f p ≫ resPr f p) := by rw [hsec]; infer_instance
  haveI : IsPreimmersion (resPt f p q φ hφ ≫ resPr f p) := by rw [hpt]; infer_instance
  have hbij : ∀ a ∈ PPts f p q φ hφ, Function.Bijective ((resPr f p).residueFieldMap a) := by
    rintro a (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact c1_bij_of_section (resPr f p) (resSec f p) z
    · exact c1_bij_of_section (resPr f p) (resPt f p q φ hφ) z
  have hcond : pullback.fst (resPr f p) (resPr f p) ≫ resPr f p =
      pullback.snd (resPr f p) (resPr f p) ≫ resPr f p := pullback.condition
  have hπ : resPr f p (pullback.fst (resPr f p) (resPr f p) y) =
      resPr f p (pullback.snd (resPr f p) (resPr f p) y) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hcond]
  have hπs : ∀ z, resPr f p (resSec f p z) = p := fun z => by
    rw [← Scheme.Hom.comp_apply, hsec, Scheme.fromSpecResidueField_apply]
  have hπt : ∀ z, resPr f p (resPt f p q φ hφ z) = q := fun z => by
    rw [← Scheme.Hom.comp_apply, hpt, Scheme.fromSpecResidueField_apply]
  have h11 : ∀ z w, resSec f p z = resSec f p w := fun z w => by
    rw [Subsingleton.elim z w]
  have h22 : ∀ z w, resPt f p q φ hφ z = resPt f p q φ hφ w := fun z w => by
    rw [Subsingleton.elim z w]
  have heq : pullback.fst (resPr f p) (resPr f p) y = pullback.snd (resPr f p) (resPr f p) y := by
    rcases h1 with ⟨z, hz⟩ | ⟨z, hz⟩ <;> rcases h2 with ⟨w, hw⟩ | ⟨w, hw⟩
    · rw [← hz, ← hw, h11 z w]
    · rcases hne with hne | hr
      · rw [← hz, ← hw, hπs, hπt] at hπ; exact absurd hπ hne
      · obtain ⟨w', hw'⟩ : resPt f p q φ hφ w ∈ Set.range (resSec f p) := hr ▸ ⟨w, rfl⟩
        rw [← hz, ← hw, ← hw', h11 z w']
    · rcases hne with hne | hr
      · rw [← hz, ← hw, hπs, hπt] at hπ; exact absurd hπ.symm hne
      · obtain ⟨z', hz'⟩ : resPt f p q φ hφ z ∈ Set.range (resSec f p) := hr ▸ ⟨z, rfl⟩
        rw [← hz, ← hw, ← hz', h11 z' w]
    · rw [← hz, ← hw, h22 z w]
  have key := c1_eq_of_bij (resPr f p) (pullback.fst (resPr f p) (resPr f p))
    (pullback.snd (resPr f p) (resPr f p)) hcond y heq (hbij _ h1)
  have hd : (Ypair f p).fromSpecResidueField y ≫ pullback.fst (resPr f p) (resPr f p) ≫
      pullback.diagonal (resPr f p) = (Ypair f p).fromSpecResidueField y := by
    apply pullback.hom_ext
    · simp
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      exact key
  refine ⟨((Ypair f p).fromSpecResidueField y ≫ pullback.fst (resPr f p) (resPr f p))
    (IsLocalRing.closedPoint _), ?_⟩
  change (((Ypair f p).fromSpecResidueField y ≫ pullback.fst (resPr f p) (resPr f p)) ≫
    pullback.diagonal (resPr f p)) _ = y
  rw [Category.assoc, hd]
  exact Scheme.fromSpecResidueField_apply _ _

/-- **C2a.**  The fibres of the finite morphism `π` over `p, q` are finite, hence so is
`fibreOffP`. -/
theorem fibreOffP_finite [CharZero k] [LocallyOfFiniteType f] (p q : X) (hp : IsClosed {p})
    (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q) : (fibreOffP f p q φ hφ).Finite := by
  obtain ⟨hfin, -⟩ := specMap_resHom_props f p hp
  haveI : IsFinite (resPr f p) := isFinite_resPr f p
  exact ((resPr f p).finite_preimage_singleton p).union
    ((resPr f p).finite_preimage_singleton q) |>.subset fun x hx => hx.2

/-- **C2b.**  The points of `π⁻¹{p, q}` are closed in `X_K` (the fibres of the finite morphism
`π` over closed points are finite discrete closed subsets). -/
theorem fibreOffP_closed [CharZero k] [LocallyOfFiniteType f] (p q : X) (hp : IsClosed {p})
    (hq : IsClosed {q}) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q) : ∀ x ∈ fibreOffP f p q φ hφ, IsClosed {x} := by
  obtain ⟨hfin, -⟩ := specMap_resHom_props f p hp
  haveI : IsFinite (resPr f p) := isFinite_resPr f p
  intro x hx
  have key : ∀ (r : X), IsClosed {r} → resPr f p x = r → IsClosed {x} := by
    intro r hr hxr
    have hqf : (resPr f p).QuasiFiniteAt x := Scheme.Hom.quasiFiniteAt _ x
    have h1 := hqf.isClopen_singleton_asFiber.isClosed
    have h2 := ((resPr f p).fiberHomeo (resPr f p x)).isClosed_image.2 h1
    simp only [Set.image_singleton, Scheme.Hom.asFiber, Homeomorph.apply_symm_apply] at h2
    have h3 : IsClosed ((resPr f p) ⁻¹' {resPr f p x}) :=
      (hxr ▸ hr).preimage (resPr f p).continuous
    have h4 := h3.isClosedEmbedding_subtypeVal.isClosedMap _ h2
    simpa using h4
  rcases hx.2 with h | h
  · exact key p hp h
  · exact key q hq h


/-- **C3 (the dimension count; book 10.2.7 + 10.2.8; `n > 2 = 2 dim W`).**  For `m ≫ 0` and
*`k`-general* `(s_i) ∈ V_m(P)^{n-1}` and every point `y` of `X_K ×_X X_K` off the diagonal with
both projections outside `P`, some `s_i` does not vanish at both `fst y` and `snd y`.

Plan: on `Y' = Y ∖ δ(T)` (dimension `n`, `Y ≅ X ×_k Spec (K ⊗_k K)`, `K ⊗_k K = K × K'`) the pullbacks
`pr₁^* s`, `pr₂^* s` are sections of two line bundles `M₁, M₂`; at every point `y ∈ Y'` outside
`pr₁⁻¹ P ∪ pr₂⁻¹ P` the `k`-linear map `V_m(P) → M₁(y) ⊕ M₂(y)` has a nonvanishing `2×2` minor
(`V_m(P)` generates `L^m` off `P`, `m ≫ 0`, and the two `K`-structures `σ₁ ≠ σ₂` on `κ(y)` differ,
`PolyRank.lean`/Dedekind independence).  Then the algebraic dimension count (`2c > dim`, a
two-row version of `bpDim_isGeneral_prime_avoid`) gives the `k`-general avoidance with
`c = n - 1`, `2(n-1) > n`. -/
theorem leaf_pair_general {n : ℕ} (hX : NPVar X k f) (hdim : topologicalKrullDim X = n)
    (hn : 3 ≤ n) (p q : X) (hp : IsClosed {p}) (hq : IsClosed {q})
    (hpns : p ∈ nonsingularLocus X) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q)
    (L' : (Xres f p).Modules) [IsInvertibleModule (Xres f p) L']
    (hL' : Scheme.Modules.IsAmple (Xres f p) L') :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → letI : Algebra k (KK p) := residueAlg f p;
      ∀ [FiniteDimensional (KK p) (VP (resG' f p) L' (PPts f p q φ hφ) m)]
        [Module k (VP (resG' f p) L' (PPts f p q φ hφ) m)]
        [IsScalarTower k (KK p) (VP (resG' f p) L' (PPts f p q φ hφ) m)]
        [FiniteDimensional k (VP (resG' f p) L' (PPts f p q φ hφ) m)],
      IsGeneral (k := k) (V := Fin (n - 1) → VP (resG' f p) L' (PPts f p q φ hφ) m)
        (fun s => ∀ y : Ypair f p, y ∉ Set.range (pullback.diagonal (resPr f p)) →
          pullback.fst (resPr f p) (resPr f p) y ∉ PPts f p q φ hφ →
          pullback.snd (resPr f p) (resPr f p) y ∉ PPts f p q φ hφ →
          ∃ i, pullback.fst (resPr f p) (resPr f p) y ∉
              KLOS.Bertini.zeroLocus (tensorPowModule (Xres f p) L' m) (sec (s i)) ∨
            pullback.snd (resPr f p) (resPr f p) y ∉
              KLOS.Bertini.zeroLocus (tensorPowModule (Xres f p) L' m) (sec (s i))) :=
  C3.leaf_pair_general_core f hX hdim hn p q hp hq hpns φ hφ L' hL'

end KLOS.Link.Res

end
