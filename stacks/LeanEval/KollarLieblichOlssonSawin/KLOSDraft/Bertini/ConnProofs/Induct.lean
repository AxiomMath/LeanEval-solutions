module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.Dim

set_option maxSynthPendingDepth 3

/-!
# The induction on the number of sections (book 10.2.3 over an algebraically closed field)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits Stacks.Chow

universe u

namespace KLOS.Bertini.Conn

variable {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K)) [IsProper g]

theorem dim_component_le {A : Scheme.{u}} {C : Set A} :
    topologicalKrullDim C ≤ topologicalKrullDim A :=
  Topology.IsInducing.subtypeVal.topologicalKrullDim_le

include g in
theorem connectedInDim_cut : ∀ (r : ℕ) (Z : Y.IdealSheafData) (L : Fin r → Y.Modules)
    [∀ i, Stacks.Ample.IsInvertibleModule Y (L i)] (_ : ∀ i, Scheme.Modules.IsAmple Y (L i))
    (s : ∀ i, Γ(L i, ⊤)) (m c d : ℕ) (_ : IsEquidimOfDim Z.subscheme m)
    (_ : IsConnectedInDim Z.subscheme c) (_ : m ≤ c + 1)
    (_ : topologicalKrullDim (cut Z L s).subscheme = d) (_ : 0 < d) (_ : m = r + d),
    IsConnectedInDim (cut Z L s).subscheme (d - 1) := by
  intro r
  induction r with
  | zero =>
    intro Z L _ hL s m c d hequi hconn hc hd hdpos hm
    rw [cut_zero]
    exact IsConnectedInDim.mono (by omega) hconn
  | succ r ih =>
    intro Z L _ hL s m c d hequi hconn hc hd hdpos hm
    rw [cut_succ] at hd ⊢
    set Z' := Z ⊔ zeroSchemeOfSection Y (L 0) (s 0) with hZ'
    have hne : Nonempty (cut Z' (fun i => L i.succ) (fun i => s i.succ)).subscheme := by
      by_contra hcon
      rw [not_nonempty_iff] at hcon
      have := (topologicalKrullDim_eq_bot_iff_isEmpty _).2 hcon
      rw [hd] at this
      exact WithBot.coe_ne_bot this
    have hne' : Nonempty Z'.subscheme := nonempty_of_le (cut_le _ _ _) hne
    have hup := dim_le_dim_cut_add g r Z' (fun i => L i.succ) (fun i => hL i.succ)
      (fun i => s i.succ) hne
    rw [hd] at hup
    have hlow := krull_lower g Z (L 0) (s 0) hequi
    have hequi' : IsEquidimOfDim Z'.subscheme (r + d) := by
      intro C hC
      refine le_antisymm ?_ ?_
      · refine dim_component_le.trans (hup.trans ?_)
        norm_cast
        omega
      · have := hlow C hC
        refine le_trans ?_ this
        norm_cast
        omega
    have hdimZ' : topologicalKrullDim Z'.subscheme = ((r + d : ℕ) : WithBot ℕ∞) := by
      refine le_antisymm ?_ ?_
      · refine hup.trans ?_
        norm_cast
        omega
      · obtain ⟨x⟩ := hne'
        have hC := irreducibleComponent_mem_irreducibleComponents x
        rw [← hequi' _ hC]
        exact dim_component_le
    obtain ⟨e⟩ := nonempty_homeo_zeroScheme_restrict (L 0) (s 0) Z
    have hdimZ'' : topologicalKrullDim (zeroSchemeOfSection Z.subscheme
        ((Scheme.Modules.pullback Z.subschemeι).obj (L 0))
        (AlgebraicGeometry.pullbackGlobalSections Z.subschemeι (L 0) (s 0))).subscheme =
        ((r + d : ℕ) : WithBot ℕ∞) := by
      rw [IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph]
      exact hdimZ'
    haveI : IsProper (Z.subschemeι ≫ g) := inferInstance
    have hH := hartshorne_ample_section (Z.subschemeι ≫ g)
      (isAmple_pullback_of_isAffineHom Z.subschemeι (L 0) (hL 0))
      (AlgebraicGeometry.pullbackGlobalSections Z.subschemeι (L 0) (s 0)) (m := m) (c := c)
      (by omega) (by omega) hequi (by rw [hdimZ'']; norm_cast; omega) hconn
    have hconn' : IsConnectedInDim Z'.subscheme (min (c - 1) (m - 2)) := IsConnectedInDim.of_homeo e hH
    exact ih Z' (fun i => L i.succ) (fun i => hL i.succ) (fun i => s i.succ) (r + d)
      (min (c - 1) (m - 2)) d hequi' hconn' (by omega) hd hdpos rfl

end KLOS.Bertini.Conn
