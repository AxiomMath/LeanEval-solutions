module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123NodesBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123NodesAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Quotient

set_option maxSynthPendingDepth 3

/-!
# E0 (weak form) for the descent from `F̄` to `F`
(see `blueprint/B-LNT-E123.md`)

`lang_neron_bar_weak` is proved here, using `lang_neron_model_pair` of `E123NodesAux.lean`, which in turn
uses `lang_neron_model_pair_finker` (`E123NodesPair.lean`); these leaves are now proved.
The transport along an isomorphism uses `ptsPost`, `ptsPostEquiv`, `trF_comp` (`E123Quotient.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory TensorProduct KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak

universe u

namespace KLOS.Descent.E123

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- **E0, weakest form (what `lang_neron_fg_of_nodes` needs).**  the strong `lang_neron_bar` (removed) without the
universal property.  The pair `(B', τ')` is any constant abelian variety with
`τ'` injective on `Fb`-points and `A'(K')/τ'B'(Fb)` finitely generated.  Proof: `hfg_of_shiodaTate`
(`GlueAbstract.lean`) for the model of `E123Model.lean`, a maximal pair from `exists_chow_trace`,
then quotient by the finite constant kernel of `τ'`.  **Missing datum for a general smooth affine
curve:** the Shioda–Tate triple `(Q, ψ, n)` of `hfg_of_shiodaTate` (`Q` f.g., `ψ : J(Abar) → Q`,
`ker ψ ⊆ {y | yⁿ ∈ τB(Fb)}`), i.e. G1 (`Φ : Pic⁰-classes → J(Abar)` onto, Tsen), G2 (`Num(T̃)` f.g.
via `LNT-gen`) and G3 (numerically trivial classes lie in the trace), all currently over `k[X]_f`
(`ModelAJ`, `RelJacobian`); G5 (finite `n`-torsion of sections) is Pic-free.

Reference: Lang–Néron over an algebraically closed field `Fb` for a function field `K'` of transcendence degree `1`; Lang, *Fundamentals of Diophantine Geometry*, Ch. 6, Thm 2; Conrad, *Chow's `K/k`-image and `K/k`-trace, and the Lang–Néron theorem*, Enseign. Math. 52 (2006). -/
theorem lang_neron_bar_weak (Fb K' : Type u) [Field Fb] [Field K'] [CharZero Fb] [IsAlgClosed Fb]
    [Algebra Fb K'] [Algebra.EssFiniteType Fb K'] (htr : Algebra.trdeg Fb K' = 1)
    (A' : Over (Spec (CommRingCat.of K'))) [GrpObj A'] [IsCommMonObj A'] [IsAbelianVariety K' A'] :
    ∃ (B' : Over (Spec (CommRingCat.of Fb))) (_ : GrpObj B') (_ : IsCommMonObj B')
      (_ : IsAbelianVariety Fb B') (τ' : (baseChangeFun Fb K').obj B' ⟶ A') (_ : IsMonHom τ'),
      Finite (trF τ').ker ∧ AddGroup.FG (Pts A' K' ⧸ (trF τ').range) := by
  obtain ⟨Abar, _, _, _, _, _, _, _, _, J, _, _, _, φ, hφi, hφ⟩ :=
    exists_abelianScheme_model Fb K' htr A'
  obtain ⟨B, i1, i2, i3, τ, hτ, hinj, hfg⟩ := lang_neron_model_pair Fb K' Abar J
  refine ⟨B, i1, i2, i3, τ ≫ φ, inferInstance, ?_, ?_⟩
  · rw [trF_comp]
    haveI : Finite (trF τ).ker := hinj
    have hk : ((ptsPost φ K').comp (trF τ)).ker = (trF τ).ker := by
      ext x
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
      exact map_eq_zero_iff _ (ptsPostEquiv φ K').injective
    rw [hk]
    exact hinj
  · have hrange : (trF τ).range.map (ptsPostEquiv φ K').toAddMonoidHom = (trF (τ ≫ φ)).range := by
      rw [trF_comp]
      ext y
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨_, ⟨x, rfl⟩, rfl⟩
    exact KLOS.MordellWeil.LN.addGroup_fg_of_equiv (QuotientAddGroup.congr _ _ (ptsPostEquiv φ K') hrange) hfg

-- `spread_trace_pair` now lives in `E123SpreadTrace.lean` (it needs `E123Wrapper`).

end KLOS.Descent.E123

end
