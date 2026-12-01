module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Main

set_option maxSynthPendingDepth 3

/-!
# Bertini for a local property `P`: global statement
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Bertini.SmoothCI

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

theorem bertini_prop_ci_aux {P : Scheme.{u} → Prop} (hP : LocalSchemeProp P) (hS : SmoothAscent P)
    (hG : GenericFibre P) [LocallyOfFiniteType f] [QuasiCompact f] {r : ℕ} (L : Fin r → X.Modules)
    [∀ i, IsInvertibleModule X (L i)]
    (V : ∀ i, LinSys f (L i)) [∀ i, FiniteDimensional k (V i)] (hV : ∀ i, IsBaseFree (V i))
    (Z : X.IdealSheafData) (hZ : P Z.subscheme) :
    ∃ F : MvPolynomial (Σ i : Fin r, Fin (Module.finrank k (V i))) k, F ≠ 0 ∧
      ∀ s : (∀ i, V i), MvPolynomial.eval (coordsSigma f V s) F ≠ 0 →
        P (cut Z L (fun i => sec (s i))).subscheme := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  choose W hxW hW using exists_trivializing_chart L
  let e := fun x i => (hW x i).some
  have hex : ∀ x : X, ∃ F : MvPolynomial (Σ i : Fin r, Fin (Module.finrank k (V i))) k, F ≠ 0 ∧
      ∀ s : (∀ i, V i), MvPolynomial.eval (coordsSigma f V s) F ≠ 0 →
        RingProp P (Γ(X, (W x).1) ⧸ (cut Z L (fun i => sec (s i))).ideal (W x)) := fun x =>
    exists_poly_local_prop f hP hS hG L V hV Z hZ (W x) (e x)
  choose F hF0 hF using hex
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x : X => ((W x).1 : Set X))
    (fun x => (W x).1.isOpen.mem_nhds (hxW x))
  refine ⟨∏ x ∈ t, F x, Finset.prod_ne_zero_iff.mpr fun x _ => hF0 x, fun s hs => ?_⟩
  apply prop_of_charts hP
  intro y
  have hy : y ∈ ⋃ x ∈ t, ((W x).1 : Set X) := by rw [ht]; trivial
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp hy
  refine ⟨W x, hyx, hF x s ?_⟩
  rw [map_prod] at hs
  exact (Finset.prod_ne_zero_iff.mp hs) x hxt

end KLOS.Bertini.SmoothCI

namespace KLOS.Bertini

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f]

/-- **Bertini for a local property `P`** (generic-fibre type): general complete intersections of a
scheme with `P` have `P`, for `P` local, ascending along smooth maps, with a generic fibre theorem. -/
theorem bertini_prop_ci {P : Scheme.{u} → Prop} (hP : SmoothCI.LocalSchemeProp P)
    (hS : SmoothCI.SmoothAscent P) (hG : SmoothCI.GenericFibre P)
    {r : ℕ} (L : Fin r → X.Modules) [∀ i, IsInvertibleModule X (L i)]
    (V : ∀ i, LinSys f (L i)) [∀ i, FiniteDimensional k (V i)] (hV : ∀ i, IsBaseFree (V i))
    (Z : X.IdealSheafData) (hZ : P Z.subscheme) :
    IsGeneral (k := k) (V := ∀ i, V i)
      (fun s => P (cut Z L (fun i => sec (s i))).subscheme) := by
  obtain ⟨F, hF0, hF⟩ := SmoothCI.bertini_prop_ci_aux f hP hS hG L V hV Z hZ
  exact isGeneral_of_basis (Pi.basis fun i => Module.finBasis k (V i)) _ F hF0
    fun s hs => hF s (by
      have : (fun p : (Σ i : Fin r, Fin (Module.finrank k (V i))) =>
          ((Pi.basis fun i => Module.finBasis k (V i)).repr s) p) =
          SmoothCI.coordsSigma f V s := by
        funext p; simp [SmoothCI.coordsSigma]
      rw [this] at hs
      exact hs)

end KLOS.Bertini

end
