module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.LocalMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.GeneralBasis

set_option maxSynthPendingDepth 3

/-!
# Bertini smoothness for complete intersections (global statement)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Bertini.SmoothCI

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

theorem exists_trivializing_chart {r : ℕ} (L : Fin r → X.Modules) [∀ i, IsInvertibleModule X (L i)]
    (x : X) : ∃ W : X.affineOpens, x ∈ W.1 ∧ ∀ i, Nonempty (Γ(L i, W.1) ≃ₗ[Γ(X, W.1)] Γ(X, W.1)) := by
  choose Wi hxWi hWi using fun i =>
    Stacks.SheafOfModules.Scheme.exists_nonempty_linearEquiv_of_isInvertible X (L i) x
  have hx : x ∈ (Finset.univ.inf Wi : X.Opens) := by
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_finset_inf]
    exact Finset.inf_induction (p := fun s : Set X => x ∈ s) (s := Finset.univ)
      (f := (SetLike.coe : X.Opens → Set X) ∘ Wi) trivial (fun a ha b hb => ⟨ha, hb⟩)
      (fun i _ => hxWi i)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVsub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx (Finset.univ.inf Wi).isOpen
  refine ⟨⟨V, hV⟩, hxV, fun i => hWi i V ?_⟩
  exact fun y hy => (Finset.inf_le (Finset.mem_univ i) : Finset.univ.inf Wi ≤ Wi i) (hVsub hy)

theorem bertini_smooth_ci_aux [QuasiCompact f] {r : ℕ} (L : Fin r → X.Modules)
    [∀ i, IsInvertibleModule X (L i)]
    (V : ∀ i, LinSys f (L i)) [∀ i, FiniteDimensional k (V i)] (hV : ∀ i, IsBaseFree (V i))
    (Z : X.IdealSheafData) (hZ : Smooth (Z.subschemeι ≫ f)) :
    ∃ F : MvPolynomial (Σ i : Fin r, Fin (Module.finrank k (V i))) k, F ≠ 0 ∧
      ∀ s : (∀ i, V i), MvPolynomial.eval (coordsSigma f V s) F ≠ 0 →
        Smooth ((cut Z L (fun i => sec (s i))).subschemeι ≫ f) := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  choose W hxW hW using exists_trivializing_chart L
  let e := fun x i => (hW x i).some
  have hex : ∀ x : X, ∃ F : MvPolynomial (Σ i : Fin r, Fin (Module.finrank k (V i))) k, F ≠ 0 ∧
      ∀ s : (∀ i, V i), MvPolynomial.eval (coordsSigma f V s) F ≠ 0 →
        RingHom.Smooth (chartMap f (cut Z L (fun i => sec (s i))) (W x)) := fun x =>
    exists_poly_local f L V hV Z hZ (W x) (e x)
  choose F hF0 hF using hex
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x : X => ((W x).1 : Set X))
    (fun x => (W x).1.isOpen.mem_nhds (hxW x))
  refine ⟨∏ x ∈ t, F x, Finset.prod_ne_zero_iff.mpr fun x _ => hF0 x, fun s hs => ?_⟩
  apply smooth_subschemeι_comp_of_charts
  intro y
  have hy : y ∈ ⋃ x ∈ t, ((W x).1 : Set X) := by rw [ht]; trivial
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp hy
  refine ⟨W x, hyx, hF x s ?_⟩
  rw [map_prod] at hs
  exact (Finset.prod_ne_zero_iff.mp hs) x hxt

end KLOS.Bertini.SmoothCI

end
