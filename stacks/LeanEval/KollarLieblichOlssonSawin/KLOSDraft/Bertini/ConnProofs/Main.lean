module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.AlgClosed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Conn.BaseChange

set_option maxSynthPendingDepth 3

/-!
# Book 10.2.3: assembly (base change to the algebraic closure)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits Stacks.Chow

universe u

namespace KLOS.Bertini.Conn

/-- The pullback of the cut along `π` is the cut of the pulled-back sections (homeomorphically). -/
def homeoPullbackCut {X XK : Scheme.{u}} (π : XK ⟶ X) {r : ℕ} (L : Fin r → X.Modules)
    [∀ i, Stacks.Ample.IsInvertibleModule X (L i)] (s : ∀ i, Γ(L i, ⊤)) :
    ↑(pullback π (cut ⊥ L s).subschemeι) ≃ₜ
      (cut ⊥ (fun i => (Scheme.Modules.pullback π).obj (L i))
        (fun i => AlgebraicGeometry.pullbackGlobalSections π (L i) (s i))).subscheme :=
  homeoOfRangeEq (pullback.fst π (cut ⊥ L s).subschemeι)
    (cut ⊥ (fun i => (Scheme.Modules.pullback π).obj (L i))
        (fun i => AlgebraicGeometry.pullbackGlobalSections π (L i) (s i))).subschemeι (by
    rw [Scheme.Pullback.range_fst, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.range_subschemeι, coe_support_cut, coe_support_cut]
    ext y
    simp [support_zeroSchemeOfSection_pullback])

theorem exists_nat_of_pos_of_add_eq {x y : WithBot ℕ∞} {r : ℕ} (hx : 0 < x)
    (h : (r : WithBot ℕ∞) + x = y) (hy : y ≠ ⊤) : ∃ d : ℕ, x = d ∧ y = ((r + d : ℕ) : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd hx (not_lt_of_ge bot_le)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      apply hy
      rw [← h]
      rfl
    | coe d => exact ⟨d, rfl, by rw [← h]; norm_cast⟩

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

theorem geometricallyConnected_of_ample_sci' [IsProper f] [IsNormal X]
    (hX : GeometricallyIrreducible f) {r : ℕ} (L : Fin r → X.Modules)
    [∀ i, Stacks.Ample.IsInvertibleModule X (L i)]
    (hL : ∀ i, Scheme.Modules.IsAmple X (L i))
    (s : ∀ i, Γ(L i, ⊤))
    (hdim : 0 < topologicalKrullDim (cut ⊥ L s).subscheme)
    (hcodim : (r : WithBot ℕ∞) + topologicalKrullDim (cut ⊥ L s).subscheme =
      topologicalKrullDim X) :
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
  obtain ⟨d, hd, hn⟩ := exists_nat_of_pos_of_add_eq hdim hcodim hfin
  have hdim' : 0 < d := by
    rw [hd] at hdim
    exact_mod_cast hdim
  have hdimK : topologicalKrullDim (pullback f (gbar (k := k)) : Scheme.{u}) =
      ((r + d : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_baseChange k (AlgebraicClosure k) π f' f hpb, ← hn]
  set Zc := cut ⊥ L s with hZc
  have hpb3 := (IsPullback.of_hasPullback π Zc.subschemeι).flip.paste_vert hpb
  have hdP2 : topologicalKrullDim (pullback π Zc.subschemeι : Scheme.{u}) = d := by
    rw [topologicalKrullDim_baseChange k (AlgebraicClosure k) _ _ _ hpb3]
    exact hd
  let e := homeoPullbackCut π L s
  have hdcut : topologicalKrullDim (cut ⊥ (fun i => (Scheme.Modules.pullback π).obj (L i))
        (fun i => AlgebraicGeometry.pullbackGlobalSections π (L i) (s i))).subscheme = d := by
    rw [← IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph]
    exact hdP2
  haveI hconnK := connectedSpace_cut_of_algClosed f' (fun i => (Scheme.Modules.pullback π).obj (L i))
    (fun i => isAmple_pullback_of_isAffineHom π (L i) (hL i))
    (fun i => AlgebraicGeometry.pullbackGlobalSections π (L i) (s i)) hdimK hdcut
    (by exact_mod_cast hdim') rfl
  have hconnP2 : ConnectedSpace (pullback π Zc.subschemeι : Scheme.{u}) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  exact hpb3.isoPullback.schemeIsoToHomeo.connectedSpace_iff.mp hconnP2

end KLOS.Bertini.Conn
