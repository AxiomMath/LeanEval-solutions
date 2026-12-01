module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.GfhAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.Main

set_option maxSynthPendingDepth 3

/-!
# Fulton–Hansen connectedness: assembly (base change to the algebraic closure)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits Stacks.Chow

universe u

namespace KLOS.Bertini.Conn

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

theorem exists_nat_of_add_one_le {x : WithBot ℕ∞} {r : ℕ} (h : ((r : WithBot ℕ∞) + 1) ≤ x)
    (hx : x ≠ ⊤) : ∃ n : ℕ, x = n ∧ r + 1 ≤ n := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd rfl hx
    | coe d =>
      refine ⟨d, rfl, ?_⟩
      have : ((r + 1 : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by exact_mod_cast h
      exact_mod_cast this

theorem geometricallyConnected_of_ample_sci_gfh' [IsProper f]
    (hX : GeometricallyIrreducible f) {r : ℕ} (L : Fin r → X.Modules)
    [∀ i, Stacks.Ample.IsInvertibleModule X (L i)]
    (hL : ∀ i, Scheme.Modules.IsAmple X (L i))
    (s : ∀ i, Γ(L i, ⊤))
    (hr : (r : WithBot ℕ∞) + 1 ≤ topologicalKrullDim X) :
    GeometricallyConnected ((cut ⊥ L s).subschemeι ≫ f) := by
  refine geometricallyConnected_of_connectedSpace_pullback_algebraicClosure k _ ?_
  set π := pullback.fst f (gbar (k := k))
  set f' := pullback.snd f (gbar (k := k))
  have hpb : IsPullback π f' f (gbar (k := k)) := IsPullback.of_hasPullback _ _
  have hirr : IrreducibleSpace (pullback f (gbar (k := k)) : Scheme.{u}) :=
    hX.geometrically_irreducibleSpace _ _ _ hpb
  haveI : IsProper f' := inferInstance
  haveI : IsAffineHom (gbar (k := k)) := inferInstance
  haveI : IsAffineHom π := by
    show IsAffineHom (pullback.fst f (gbar (k := k)))
    exact isAffineHom_isStableUnderBaseChange.of_isPullback hpb.flip inferInstance
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hfin : topologicalKrullDim X ≠ ⊤ :=
    topologicalKrullDim_ne_top_of_locallyOfFiniteType k f
  obtain ⟨n, hn, hrn⟩ := exists_nat_of_add_one_le hr hfin
  have hdimK : topologicalKrullDim (pullback f (gbar (k := k)) : Scheme.{u}) = n := by
    rw [topologicalKrullDim_baseChange k (AlgebraicClosure k) π f' f hpb, hn]
  set Zc := cut ⊥ L s with hZc
  have hpb3 := (IsPullback.of_hasPullback π Zc.subschemeι).flip.paste_vert hpb
  let e := homeoPullbackCut π L s
  let e0 : (⊥ : (pullback f (gbar (k := k)) : Scheme.{u}).IdealSheafData).subscheme ≃ₜ
      (pullback f (gbar (k := k)) : Scheme.{u}) :=
    (asIso (⊥ : (pullback f (gbar (k := k)) : Scheme.{u}).IdealSheafData).subschemeι).schemeIsoToHomeo
  have h2 : IsConnectedInDim (⊥ : (pullback f (gbar (k := k)) : Scheme.{u}).IdealSheafData).subscheme
      (n - 1) :=
    IsConnectedInDim.of_homeo e0.symm
      (IsConnectedInDim.mono (Nat.sub_le n 1) (isConnectedInDim_of_irreducible _ hdimK))
  have h3 : ((n - 1 + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim
      (⊥ : (pullback f (gbar (k := k)) : Scheme.{u}).IdealSheafData).subscheme := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ e0.isHomeomorph, hdimK]
    exact_mod_cast (by omega : n - 1 + 1 ≤ n)
  have hconnK := connectedInDim_cut_gfh f' r ⊥ (fun i => (Scheme.Modules.pullback π).obj (L i))
    (fun i => isAmple_pullback_of_isAffineHom π (L i) (hL i))
    (fun i => AlgebraicGeometry.pullbackGlobalSections π (L i) (s i)) (n - 1) (by omega) h2 h3
  haveI := hconnK.connectedSpace
  have hconnP2 : ConnectedSpace (pullback π Zc.subschemeι : Scheme.{u}) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  exact hpb3.isoPullback.schemeIsoToHomeo.connectedSpace_iff.mp hconnP2

end KLOS.Bertini.Conn
