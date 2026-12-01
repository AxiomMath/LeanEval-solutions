module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Chart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.CutAlgebra

set_option maxSynthPendingDepth 3

/-!
# Local (affine chart) description of `cut Z L s`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Bertini.SmoothCI

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The ring map `k → Γ(X, W)`. -/
def algW (W : X.affineOpens) : k →+* Γ(X, W.1) :=
  (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom.comp (Stacks.Bertini.baseRingHom k f)

/-- The function on `W` representing a section of `L`, w.r.t. a trivialization `e` over `W`. -/
def chartFun {L : X.Modules} {W : X.affineOpens}
    (e : Γ(L, W.1) ≃ₗ[Γ(X, W.1)] Γ(X, W.1)) (s : Γ(L, ⊤)) : Γ(X, W.1) :=
  e (L.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op s)

theorem chartFun_add {L : X.Modules} {W : X.affineOpens}
    (e : Γ(L, W.1) ≃ₗ[Γ(X, W.1)] Γ(X, W.1)) (s t : Γ(L, ⊤)) :
    chartFun e (s + t) = chartFun e s + chartFun e t := by
  simp [chartFun]

theorem chartFun_smul {L : X.Modules} {W : X.affineOpens}
    (e : Γ(L, W.1) ≃ₗ[Γ(X, W.1)] Γ(X, W.1)) (c : k) (s : Stacks.Bertini.globalSections k f L) :
    chartFun e (c • s : Stacks.Bertini.globalSections k f L) = algW f W c * chartFun e s := by
  have h : ((c • s : Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) =
      (show Γ(X, ⊤) from Stacks.Bertini.baseRingHom k f c) • (show Γ(L, ⊤) from s) := rfl
  unfold chartFun
  rw [h, Scheme.Modules.map_smul]
  simp only [map_smul, smul_eq_mul]
  rfl

theorem ideal_finset_sup {ι : Type*} (s : Finset ι) (F : ι → X.IdealSheafData) (U : X.affineOpens) :
    (s.sup F).ideal U = s.sup (fun i => (F i).ideal U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Scheme.IdealSheafData.ideal_sup]
    simp only [Pi.sup_apply, ih]

theorem agInvertible {L : X.Modules} [IsInvertibleModule X L] :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf
    (structureSheafRing X.toRingedSpace).property L).1
      inferInstance

theorem zero_ideal_eq {L : X.Modules} [IsInvertibleModule X L] (s : Γ(L, ⊤)) (W : X.affineOpens)
    (e : Γ(L, W.1) ≃ₗ[Γ(X, W.1)] Γ(X, W.1)) :
    (zeroSchemeOfSection X L s).ideal W = Ideal.span {chartFun e s} := by
  haveI := agInvertible (X := X) (L := L)
  exact Stacks.Divisors.zeroScheme_ideal_of_trivialization X L s W e _ rfl

theorem cut_ideal {r : ℕ} (L : Fin r → X.Modules) [∀ i, IsInvertibleModule X (L i)]
    (s : ∀ i, Γ(L i, ⊤)) (Z : X.IdealSheafData) (W : X.affineOpens)
    (e : ∀ i, Γ(L i, W.1) ≃ₗ[Γ(X, W.1)] Γ(X, W.1)) :
    (cut Z L s).ideal W = Z.ideal W ⊔ Ideal.span (Set.range fun i => chartFun (e i) (s i)) := by
  classical
  have h1 : (cut Z L s).ideal W = Z.ideal W ⊔
      Finset.univ.sup (fun i => (zeroSchemeOfSection X (L i) (s i)).ideal W) := by
    have h0 : (cut Z L s).ideal W = Z.ideal W ⊔
        (Finset.univ.sup fun i => zeroSchemeOfSection X (L i) (s i)).ideal W := by
      unfold cut
      rw [Scheme.IdealSheafData.ideal_sup]
      rfl
    rw [h0, ideal_finset_sup]
  rw [h1]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    rw [zero_ideal_eq (s i) W (e i)]
    exact Ideal.span_mono (by simp)
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have : chartFun (e i) (s i) ∈ (zeroSchemeOfSection X (L i) (s i)).ideal W := by
      rw [zero_ideal_eq (s i) W (e i)]
      exact Ideal.subset_span rfl
    exact (Finset.le_sup (f := fun i => (zeroSchemeOfSection X (L i) (s i)).ideal W)
      (Finset.mem_univ i)) this

theorem exists_chartFun_notMem {L : X.Modules} [IsInvertibleModule X L] (V : LinSys f L)
    (hV : IsBaseFree V) (W : X.affineOpens) (e : Γ(L, W.1) ≃ₗ[Γ(X, W.1)] Γ(X, W.1))
    (q : PrimeSpectrum Γ(X, W.1)) : ∃ s ∈ V, chartFun e s ∉ q.asIdeal := by
  set x : X := W.2.fromSpec q with hx
  have hxW : x ∈ W.1 := by
    have h1 : x ∈ Set.range W.2.fromSpec := Set.mem_range_self q
    rw [W.2.range_fromSpec] at h1
    exact h1
  obtain ⟨s, hs, hxs⟩ := hV x
  refine ⟨s, hs, fun hmem => hxs ?_⟩
  show x ∈ (zeroSchemeOfSection X L s).supportSet
  rw [Scheme.IdealSheafData.mem_supportSet_iff_of_mem hxW, zero_ideal_eq s W e]
  have : x ∈ X.zeroLocus (U := W.1) (Ideal.span {chartFun e s} : Set Γ(X, W.1)) ∩ W.1 := by
    rw [← W.2.fromSpec_image_zeroLocus]
    refine ⟨q, ?_, rfl⟩
    show (Ideal.span {chartFun e s} : Set Γ(X, W.1)) ⊆ q.asIdeal
    exact fun a ha => Ideal.span_le.2 (by simpa using hmem) ha
  exact this.1

theorem algW_eq (W : X.affineOpens) :
    algW f W = (f.appLE ⊤ W.1 le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom := by
  rfl

theorem algebraMap_quotient_eq (I : X.IdealSheafData) (W : X.affineOpens) :
    letI : Algebra k Γ(X, W.1) := (algW f W).toAlgebra
    algebraMap k (Γ(X, W.1) ⧸ I.ideal W) =
      (chartMap f I W).comp (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.toRingHom := by
  letI : Algebra k Γ(X, W.1) := (algW f W).toAlgebra
  ext x
  show Ideal.Quotient.mk _ (algW f W x) = _
  rw [algW_eq]
  rfl

theorem smooth_chartMap_iff (I : X.IdealSheafData) (W : X.affineOpens) :
    RingHom.Smooth (chartMap f I W) ↔
      letI : Algebra k Γ(X, W.1) := (algW f W).toAlgebra
      Algebra.Smooth k (Γ(X, W.1) ⧸ I.ideal W) := by
  letI : Algebra k Γ(X, W.1) := (algW f W).toAlgebra
  rw [← RingHom.smooth_algebraMap, algebraMap_quotient_eq]
  constructor
  · intro h
    exact RingHom.Smooth.propertyIsLocal.respectsIso.2 (chartMap f I W)
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm h
  · intro h
    have := RingHom.Smooth.propertyIsLocal.respectsIso.2 _
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv h
    convert this using 1
    ext x
    simp

/-- `chartFun` as an additive map. -/
def chartFunHom {L : X.Modules} {W : X.affineOpens}
    (e : Γ(L, W.1) ≃ₗ[Γ(X, W.1)] Γ(X, W.1)) : Γ(L, ⊤) →+ Γ(X, W.1) where
  toFun := chartFun e
  map_zero' := by simp [chartFun]
  map_add' := chartFun_add e

theorem chartFun_linear_comb {L : X.Modules} {W : X.affineOpens}
    (e : Γ(L, W.1) ≃ₗ[Γ(X, W.1)] Γ(X, W.1)) {ι : Type*} [Fintype ι] (c : ι → k)
    (x : ι → Stacks.Bertini.globalSections k f L) :
    chartFun e (∑ m, c m • x m : Stacks.Bertini.globalSections k f L) =
      ∑ m, algW f W (c m) * chartFun e (x m) := by
  have h1 : chartFun e (∑ m, c m • x m : Stacks.Bertini.globalSections k f L) =
      ∑ m, chartFun e (c m • x m : Stacks.Bertini.globalSections k f L) :=
    map_sum (chartFunHom e) (fun m => (c m • x m : Stacks.Bertini.globalSections k f L)) Finset.univ
  rw [h1]
  exact Finset.sum_congr rfl fun m _ => chartFun_smul f e (c m) (x m)

theorem chartFun_expand {L : X.Modules} {W : X.affineOpens}
    (e : Γ(L, W.1) ≃ₗ[Γ(X, W.1)] Γ(X, W.1)) (V : LinSys f L) [FiniteDimensional k V] (v : V) :
    chartFun e (sec v) = ∑ m, algW f W ((Module.finBasis k V).repr v m) *
      chartFun e (sec (Module.finBasis k V m)) := by
  have h : (v : Stacks.Bertini.globalSections k f L) =
      ∑ m, ((Module.finBasis k V).repr v m) • ((Module.finBasis k V m : V) :
        Stacks.Bertini.globalSections k f L) := by
    have h0 : (v : Stacks.Bertini.globalSections k f L) =
        ((∑ m, ((Module.finBasis k V).repr v m) • (Module.finBasis k V m) : V) :
          Stacks.Bertini.globalSections k f L) := by
      rw [Module.Basis.sum_repr]
    rw [h0, Submodule.coe_sum]
    rfl
  exact (congrArg (chartFun e) h).trans (chartFun_linear_comb f e _ _)

theorem smooth_quot_sup {A : Type u} [CommRing A] [Algebra k A] (J S : Ideal A)
    (h : Algebra.Smooth k ((A ⧸ J) ⧸ S.map (Ideal.Quotient.mkₐ k J))) :
    Algebra.Smooth k (A ⧸ (J ⊔ S)) :=
  Algebra.Smooth.of_equiv (DoubleQuot.quotQuotEquivQuotSupₐ k J S)

theorem sum_filter_sigma {r : ℕ} {n : Fin r → ℕ} {M : Type*} [AddCommMonoid M] (i : Fin r)
    (g : (Σ j : Fin r, Fin (n j)) → M) :
    ∑ p ∈ Finset.univ.filter (fun p : Σ j : Fin r, Fin (n j) => p.1 = i), g p =
      ∑ m : Fin (n i), g ⟨i, m⟩ := by
  classical
  rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

end KLOS.Bertini.SmoothCI

end
