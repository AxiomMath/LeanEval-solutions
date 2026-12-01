module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniCutStep
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Algebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Linear
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Jets
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Glue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.DimCount

set_option maxSynthPendingDepth 3

/-!
# Bertini through a base point, in the Bertini cluster's language (book 10.1.16, 8.7.8, 8.7.10)

Sub-statements behind `exists_lisci_transversal` and `exists_lisci_pair` (`Link/Residue.lean`).
They are phrased with `KLOS.Bertini.IsGeneral`, `vanishingSections` and `zeroLocus`, hence can be
moved to `KLOSDraft/Bertini/` as they are.  `V_m(P) = vanishingSections k f (redIdeal P) L m` is the
linear system `|L^m|(-P)` of sections of `L^m` vanishing on the (reduced) closed set `closure P`.

* `finiteDimensional_vanishingSections` (properness).
* `bertini_points_ci` (**S1**): general complete intersection `W = Z(s₁) ∩ ⋯ ∩ Z(s_c)` of
  `s_i ∈ V_m(P)`, `c < n`: each `Z(s_i)` is a prime divisor, `W` is irreducible of dimension `n - c`,
  and `W` is regular at a given nonsingular `p₀ ∈ P`.
* `bertini_points_transversal` (**S2**): `c ≥ 2`, `Z` a curve regular at `p ∈ P`, `P = {p}`: then
  `Z ∩ W = {p}` and `Z ∩ W` is reduced.
* `zeroLocus_eq_compl_nonvanishing`: bridge to `nonvanishingLocus` / `InQL`.
Wiring: `isLisci_of_sections`, and the proofs of the two theorems of `Residue.lean` in
`ResidueProofs/LisciWiring.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS

namespace Link

namespace Res

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L]

/-- `V_m(P)`: sections of `L^m` vanishing on (the reduced closed set) `closure P`. -/
abbrev VP (P : Set X) (m : ℤ) := vanishingSections k f (redIdeal P) L m

/-- The intersection of the zero loci of a tuple of sections of `L^m`. -/
def tupleLocus {c : ℕ} {P : Set X} {m : ℤ} (s : Fin c → VP f L P m) : Set X :=
  ⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (s i))

/-- Global sections of `L^m` are finite dimensional (`f` proper). -/
theorem finiteDimensional_vanishingSections [IsProper f] (P : Set X) (m : ℤ) :
    FiniteDimensional k (VP f L P m) :=
  Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections k f _ L m

/-- **S1** (book 10.1.16(1),(4) for `Z_i = X`, applied `c` times; difficulty: hard).
`X` normal projective geometrically irreducible of dimension `n`, `L` ample, `P` a finite set of
closed points, `p₀ ∈ P` nonsingular, `c < n`.  For `m ≫ 0` and *general* `(s₁,…,s_c) ∈ V_m(P)^c`:
every `Z(s_i)` is a prime divisor, `W = ⋂ Z(s_i)` is irreducible of dimension `n - c`, contains `P`
and is regular at `p₀`. -/
theorem bertini_points_ci [CharZero k] [IsProper f] {n : ℕ} (hX : NPVar X k f)
    (hdim : topologicalKrullDim X = n) (hL : Scheme.Modules.IsAmple X L)
    (P : Set X) (hPf : P.Finite) (hPc : ∀ x ∈ P, IsClosed {x}) (p₀ : X) (hp₀ : p₀ ∈ P)
    (hp₀ns : p₀ ∈ nonsingularLocus X) (c : ℕ) (hc : c < n) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ [FiniteDimensional k (VP f L P m)],
      IsGeneral (k := k) (V := Fin c → VP f L P m)
        (fun s => (∃ H : Fin c → CodimOne X,
            ∀ i, PD (H i) = KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (s i))) ∧
          P ⊆ tupleLocus f L s ∧ IsIrreducible (tupleLocus f L s) ∧
          topologicalKrullDim (tupleLocus f L s) = ((n - c : ℕ) : WithBot ℕ∞) ∧
          ∃ w : redSub (tupleLocus f L s), redSubι (tupleLocus f L s) w = p₀ ∧
            IsRegularLocalRing ((redSub (tupleLocus f L s)).presheaf.stalk w)) := by
  classical
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI := hX.charZero
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  obtain ⟨m₁, h1⟩ := KLOS.Bertini.bertini_tuple_irreducible f L hX hdim hL P hPf hPc c hc
  haveI hreg : IsRegularLocalRing (X.presheaf.stalk p₀) := hp₀ns
  have hcn : c ≤ Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk p₀))
      (IsLocalRing.CotangentSpace (X.presheaf.stalk p₀)) := by
    rw [BP.finrank_cotangent_eq_dim f hdim p₀ (hPc p₀ hp₀) hreg]; exact hc.le
  obtain ⟨m₂, h2⟩ := BP.jets_general f L hL P hPf hPc p₀ hp₀ (RingHom.id _)
    Function.surjective_id c hcn
  refine ⟨max m₁ m₂, fun m hm _ => ?_⟩
  have g1 := h1 m (le_trans (le_max_left _ _) hm)
  have g2 := h2 m (le_trans (le_max_right _ _) hm)
  refine (g1.and g2).mono fun s ⟨⟨⟨H, hH⟩, hP, hirr, hdimW⟩, hjet⟩ => ?_
  refine ⟨⟨H, hH⟩, hP, hirr, hdimW, ?_⟩
  choose t ht using fun i => BP.exists_stalk_zeroScheme_eq_span (tensorPowModule X L m) (sec (s i)) p₀
  obtain ⟨htm, hind⟩ := hjet t ht
  obtain ⟨hprime, hregq⟩ := BP.regular_quotient_of_cotangent_indep t htm hind
  exact BP.regular_stalk_redSub_of_quotient (tensorPowModule X L m) (fun i => sec (s i)) p₀ t ht
    htm hprime hregq

/-- **S2** (transversality at a point; difficulty: hard; book 8.7.8/8.7.10 `(1)⇒(2)`).
`Z` an irreducible closed curve, regular at (the point `z` over) the closed point `p`, `c ≥ 2`.
For `m ≫ 0` and general `(s_i) ∈ V_m({p})^c`, `Z ∩ ⋂ Z(s_i) = {p}` and the scheme-theoretic
intersection is reduced (`s₁` is a uniformizer of `Z` at `p`, `Z(s₁) ∩ Z` meets `Z` only at `p` by
`m ≫ 0` and generality, `s₂` kills the remaining points). -/
theorem bertini_points_transversal [CharZero k] [IsProper f] {n : ℕ} (hX : NPVar X k f)
    (hdim : topologicalKrullDim X = n) (hL : Scheme.Modules.IsAmple X L)
    (p : X) (hp : IsClosed {p}) (hpns : p ∈ nonsingularLocus X)
    (Z : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z) (hZd : topologicalKrullDim Z = 1)
    (z : redSub Z) (hz : redSubι Z z = p) (hzreg : IsRegularLocalRing ((redSub Z).presheaf.stalk z))
    (c : ℕ) (hc2 : 2 ≤ c) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ [FiniteDimensional k (VP f L {p} m)],
      IsGeneral (k := k) (V := Fin c → VP f L {p} m)
        (fun s => Z ∩ tupleLocus f L s = {p} ∧ IsReduced (interSch Z (tupleLocus f L s))) := by
  classical
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI := hX.charZero
  subst hz
  set p := redSubι Z z with hpdef
  have hPc : ∀ x ∈ ({p} : Set X), IsClosed {x} := fun x hx => by
    rw [Set.mem_singleton_iff.1 hx]; exact hp
  have hc1 : (1 : ℕ) ≤ Module.finrank (IsLocalRing.ResidueField ((redSub Z).presheaf.stalk z))
      (IsLocalRing.CotangentSpace ((redSub Z).presheaf.stalk z)) := by
    rw [BP.finrank_cotangent_eq_one Z hZ hZd z hp hzreg]
  haveI : IsLocalHom ((redSubι Z).stalkMap z).hom := inferInstance
  obtain ⟨m₁, h1⟩ := BP.jets_general f L hL {p} (Set.finite_singleton p) hPc p rfl
    ((redSubι Z).stalkMap z).hom (BP.stalkMap_subschemeι_surjective (redIdeal Z) z) 1 hc1
  obtain ⟨m₂, h2⟩ := BP.general_tuple_misses_curve f L hL p hp Z hZ hZd c hc2
  refine ⟨max m₁ m₂, fun m hm _ => ?_⟩
  have g1 := h1 m (le_trans (le_max_left _ _) hm)
  have g2 := h2 m (le_trans (le_max_right _ _) hm)
  have hc0 : 0 < c := by omega
  have hsurj : Function.Surjective
      (LinearMap.pi fun _ : Fin 1 => (LinearMap.proj (R := k) (φ := fun _ : Fin c => VP f L {p} m)
        ⟨0, hc0⟩)) := fun v => ⟨fun _ => v 0, by
      funext i
      have : i = 0 := Subsingleton.elim _ _
      subst this; rfl⟩
  have g1' := BP.isGeneral_of_surjective (k := k) _ hsurj g1
  refine (g1'.and g2).mono fun s ⟨hjet, hmiss⟩ => ?_
  have hpZ : p ∈ Z := by
    have : p ∈ Set.range (redSubι Z) := ⟨z, rfl⟩
    rwa [range_redSubι_of_closed hZ.1] at this
  have hpW : p ∈ tupleLocus f L s := by
    refine Set.mem_iInter.2 fun i => ?_
    exact BP.mem_zeroLocus_of_mem_vanishingSections f L _ m (s i) p (by
      have h := Scheme.IdealSheafData.coe_support_vanishingIdeal (X := X)
        (⟨closure {p}, isClosed_closure⟩ : TopologicalSpace.Closeds X)
      have hmem : p ∈ ((Scheme.IdealSheafData.vanishingIdeal
        (⟨closure {p}, isClosed_closure⟩ : TopologicalSpace.Closeds X)).support : Set X) := by
        rw [h]; exact subset_closure rfl
      exact hmem)
  have hZW : Z ∩ tupleLocus f L s = {p} := by
    ext x
    constructor
    · rintro ⟨hxZ, hxW⟩
      by_contra hne
      obtain ⟨i, hi⟩ := hmiss x hxZ hne
      exact hi (Set.mem_iInter.1 hxW i)
    · intro hx
      rw [Set.mem_singleton_iff.1 hx]; exact ⟨hpZ, hpW⟩
  refine ⟨hZW, ?_⟩
  choose t ht using fun i => BP.exists_stalk_zeroScheme_eq_span (tensorPowModule X L m) (sec (s i)) p
  obtain ⟨htm, hind⟩ := hjet (fun _ => t ⟨0, hc0⟩) (fun _ => ht ⟨0, hc0⟩)
  have hne : (IsLocalRing.maximalIdeal ((redSub Z).presheaf.stalk z)).toCotangent
      ⟨((redSubι Z).stalkMap z).hom (t ⟨0, hc0⟩), htm 0⟩ ≠ 0 := hind.ne_zero 0
  have hspan := BP.span_eq_maximalIdeal_of_cotangent _ (htm 0) hne
    (BP.finrank_cotangent_eq_one Z hZ hZd z hp hzreg)
  have hker : RingHom.ker ((redSubι Z).stalkMap z).hom = IdealSheafData.stalk (redIdeal Z) p :=
    BP.ker_stalkMap_subschemeι (redIdeal Z) z
  have hsurjZ : Function.Surjective ((redSubι Z).stalkMap z).hom :=
    BP.stalkMap_subschemeι_surjective (redIdeal Z) z
  refine BP.isReduced_interSch_of_stalk Z (tupleLocus f L s) hZ.1 ?_ p hZW ?_
  · exact isClosed_iInter fun i => (Stacks.Chow.zeroSchemeOfSection X _ _).support.isClosed
  · intro y hy
    have hy' : ((redSubι Z).stalkMap z).hom y ∈ Ideal.span
        {((redSubι Z).stalkMap z).hom (t ⟨0, hc0⟩)} := by
      rw [hspan]
      exact (IsLocalRing.mem_maximalIdeal _).2 (fun hu => (IsLocalRing.mem_maximalIdeal y).1 hy
        (isUnit_of_map_unit _ _ hu))
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hy'
    obtain ⟨a', rfl⟩ := hsurjZ a
    have : y - a' * t ⟨0, hc0⟩ ∈ IdealSheafData.stalk (redIdeal Z) p := by
      rw [← hker]; simp [RingHom.mem_ker, map_sub, map_mul, ha]
    have hmem : y = (y - a' * t ⟨0, hc0⟩) + a' * t ⟨0, hc0⟩ := by ring
    rw [hmem]
    refine Submodule.add_mem_sup ?_ ?_
    · exact this
    · refine Ideal.mul_mem_left _ _ ?_
      exact BP.span_le_stalk_redIdeal (tensorPowModule X L m) (fun i => sec (s i)) p t ht
        (Ideal.subset_span ⟨⟨0, hc0⟩, rfl⟩)

/-- Zero locus vs non-vanishing locus for an invertible module (Stacks, tag 01 `nonvanishing`;
`Stacks.nonvanishingLocus_eq_compl_supportSet_zeroScheme`). -/
theorem zeroLocus_eq_compl_nonvanishing (M : X.Modules) [IsInvertibleModule X M] (s : Γ(M, ⊤)) :
    KLOS.Bertini.zeroLocus M s = (Stacks.Ample.nonvanishingLocus M s)ᶜ := by
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    Stacks.AmpleBridge.isInvertible_ringedSpace M
  ext x
  rw [Set.mem_compl_iff, mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M s x, not_not]
  rfl

end Res

end Link

end KLOS

end
