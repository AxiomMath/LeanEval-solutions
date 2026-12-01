module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.ZeroSupp
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniCutStep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ReducedDivL3

set_option maxSynthPendingDepth 3

/-!
# A general section of a high power of an ample sheaf has integral zero scheme

Bertini II (`bertini_tuple_irreducible` with `c = 1`, `P = ∅`) gives a prime divisor `H` with
`Z(s) = closure {H}` for general `s ∈ Γ(L^m)`; Bertini for geometric reducedness
(`bertini_16_geomReduced` with `W = ∅`, `Z = X`) makes `Z(s)` reduced; together `Z(s)` is integral.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini

universe u

namespace KLOS.ODB

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [IsProper f] {L : X.Modules} [IsInvertibleModule X L]

/-- The ideal sheaf of the empty closed subscheme. -/
abbrev emptyIdeal (X : Scheme.{u}) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure (∅ : Set X), isClosed_closure⟩

theorem emptyIdeal_support_empty (x : X) : x ∉ (emptyIdeal X).support := by
  have : ((emptyIdeal X).support : Set X) = closure (∅ : Set X) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  intro h
  have h' : x ∈ ((emptyIdeal X).support : Set X) := h
  rw [this] at h'
  simpa using h'

theorem emptyIdeal_compl : ((emptyIdeal X).support.compl : X.Opens) = ⊤ := by
  ext x
  simpa using emptyIdeal_support_empty x

theorem bot_subschemeι_geomReduced [IsReduced X] [PerfectField k] :
    GeometricallyReduced ((⊥ : X.IdealSheafData).subschemeι ≫ f) := by
  rw [KLOS.geometricallyReduced_iff_isReduced]
  haveI : IsIso (⊥ : X.IdealSheafData).subschemeι := inferInstance
  exact isReduced_of_isOpenImmersion (⊥ : X.IdealSheafData).subschemeι

theorem isReduced_of_opens_eq_top {Y : Scheme.{u}} (U : Y.Opens) (hU : U = ⊤) (h : IsReduced U) :
    IsReduced Y := by
  subst hU
  exact isReduced_of_isOpenImmersion (Scheme.topIso Y).inv

/-- Reducedness of a member from geometric reducedness of the off-base scheme. -/
theorem isReduced_zero_of_geomReduced (M : X.Modules) (s : Γ(M, ⊤))
    (h : GeometricallyReduced (offBaseHom f (⊥ ⊔ zeroSchemeOfSection X M s) (emptyIdeal X))) :
    IsReduced (zeroSchemeOfSection X M s).subscheme := by
  rw [bot_sup_eq] at h
  haveI : PerfectField k := PerfectField.ofCharZero
  have h1 := (KLOS.geometricallyReduced_iff_isReduced _).1 h
  refine isReduced_of_opens_eq_top
    ((zeroSchemeOfSection X M s).subschemeι ⁻¹ᵁ ((emptyIdeal X).support.compl : X.Opens)) ?_ h1
  rw [emptyIdeal_compl]
  exact Scheme.Hom.preimage_top _

theorem exists_good_section (hX : NPVar X k f) (d : ℕ) (hd : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (hL : Scheme.Modules.IsAmple X L) :
    ∃ m : ℤ, 1 ≤ m ∧ ∃ s : Γ(tensorPowModule X L m, ⊤),
      (∃ H : CodimOne X, closure {H.1} = zeroLocus (tensorPowModule X L m) s) ∧
      IsReduced (zeroSchemeOfSection X (tensorPowModule X L m) s).subscheme := by
  haveI := hX.isIntegral
  haveI : Infinite k := CharZero.infinite k
  haveI : PerfectField k := PerfectField.ofCharZero
  haveI : GeometricallyReduced f := (KLOS.geometricallyReduced_iff_isReduced f).2 inferInstance
  obtain ⟨m₀, hm₀⟩ := bertini_tuple_irreducible f L hX hdX hL ∅ Set.finite_empty
    (fun x hx => hx.elim) 1 (by omega)
  have hZred : ∀ i : Fin 1, GeometricallyReduced
      (((fun _ : Fin 1 => (⊥ : X.IdealSheafData)) i).subschemeι ≫ f) := fun i =>
    bot_subschemeι_geomReduced
  obtain ⟨n₀, hn₀⟩ := bertini_16_geomReduced f hL (emptyIdeal X) (fun _ : Fin 1 => (⊥ : X.IdealSheafData)) hZred
  set m := max (max m₀ n₀) 1 with hm
  have h1 : m₀ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : n₀ ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : 1 ≤ m := le_max_right _ _
  haveI : FiniteDimensional k (vanishingSections k f (emptyIdeal X) L m) :=
    Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections k f _ L m
  have g1 := hm₀ m h1
  have g2 := hn₀ m h2
  have g1' := g1.of_linearEquiv
    (LinearEquiv.funUnique (Fin 1) k (vanishingSections k f (emptyIdeal X) L m)).symm
  obtain ⟨s, hs1, hs2⟩ := ((g1'.mono (fun s h => h.1)).and (g2.mono (fun s h => h 0))).exists
  obtain ⟨H, hH⟩ := hs1
  refine ⟨m, h3, sec s, ⟨H 0, hH 0⟩, ?_⟩
  exact isReduced_zero_of_geomReduced _ _ hs2

end KLOS.ODB

end
