module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S2Proofs.Morphism
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S2Proofs.Integral
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S2Proofs.Finiteness

set_option maxSynthPendingDepth 3

/-!
# S2 proofs: `g_c` is locally quasi-finite
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

/-- In an integral scheme `Y` mapping injectively to `C`, with image inside `closure {c}` for a
point `c` of height `1`, every non-generic point is closed. -/
theorem isClosed_singleton_of_ne_genericPoint {C Y : Scheme.{u}} [IsIntegral Y] (j : Y ⟶ C)
    (hj : Function.Injective j) {c : C} (hc : height c = 1) (hjc : ∀ y, c ⤳ j y) {x : Y}
    (hx : x ≠ genericPoint Y) : IsClosed {x} := by
  refine closure_subset_iff_isClosed.1 ?_
  intro z hz
  by_contra hne
  have hxz : x ⤳ z := specializes_iff_mem_closure.2 hz
  have hzx : z ≠ x := hne
  have hξx : genericPoint Y ⤳ x := (genericPoint_spec Y).specializes (Set.mem_univ x)
  have h1 : j z < j x := lt_of_le_not_ge (Scheme.le_iff_specializes.2 (hxz.map j.continuous))
    (fun h => hzx (hj (Specializes.antisymm (hxz.map j.continuous)
      (Scheme.le_iff_specializes.1 h)).eq.symm))
  have h2 : j x < j (genericPoint Y) :=
    lt_of_le_not_ge (Scheme.le_iff_specializes.2 (hξx.map j.continuous))
    (fun h => hx (hj (Specializes.antisymm (Scheme.le_iff_specializes.1 h)
      (hξx.map j.continuous)).eq))
  have hw : j (genericPoint Y) ≤ c := Scheme.le_iff_specializes.2 (hjc _)
  have a1 := height_add_one_le h1
  have a2 := height_add_one_le h2
  have a3 := height_mono hw
  have : (2 : ℕ∞) ≤ 1 := calc
    (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
    _ ≤ height (j z) + 1 + 1 := by gcongr; exact bot_le
    _ ≤ height (j x) + 1 := add_le_add_left a1 1
    _ ≤ height (j (genericPoint Y)) := a2
    _ ≤ height c := a3
    _ = 1 := hc
  exact absurd this (by norm_num)

theorem not_isClosed_genericPoint_affLine (k : Type u) [Field k] :
    ¬ IsClosed {genericPoint (AffLine k)} := by
  intro h
  have h1 : closure {genericPoint (AffLine k)} = Set.univ := (genericPoint_spec (AffLine k)).def
  rw [h.closure_eq] at h1
  have h2 : AffLine.pt (Polynomial.X : k[X]) Polynomial.irreducible_X ∈
      ({genericPoint (AffLine k)} : Set (AffLine k)) := by rw [h1]; trivial
  have h3 : (AffLine.pt (Polynomial.X : k[X]) Polynomial.irreducible_X : AffLine k) =
      genericPoint (AffLine k) := h2
  have h4 : genericPoint (AffLine k) = (⊥ : PrimeSpectrum k[X]) :=
    genericPoint_eq_bot_of_affine (CommRingCat.of k[X])
  have h5 : @Eq (PrimeSpectrum k[X]) (AffLine.pt (Polynomial.X : k[X]) Polynomial.irreducible_X)
      ⊥ := h3.trans h4
  have h6 := congrArg PrimeSpectrum.asIdeal h5
  have h7 : (Polynomial.X : k[X]) ∈ Ideal.span {(Polynomial.X : k[X])} := Ideal.subset_span rfl
  change Ideal.span {(Polynomial.X : k[X])} = ⊥ at h6
  rw [h6] at h7
  exact Polynomial.X_ne_zero ((Ideal.mem_bot).1 h7)

theorem finite_of_closed_points {Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace Y] {S : Set Y}
    (hS : IsClosed S) (hpt : ∀ x ∈ S, IsClosed {x}) : S.Finite := by
  obtain ⟨T, hTf, hTc, hTi, rfl⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hS
  refine hTf.sUnion fun t ht => ?_
  obtain ⟨z, hz⟩ := QuasiSober.sober (hTi t ht) (hTc t ht)
  have hzt : z ∈ t := hz.mem
  have hzS : z ∈ ⋃₀ T := Set.mem_sUnion.2 ⟨t, ht, hzt⟩
  refine (Set.finite_singleton z).subset ?_
  rw [← hz.def, (hpt z hzS).closure_eq]

theorem locallyQuasiFinite_of_closed_points {Y : Scheme.{u}} {k : Type u} [Field k] [IsIntegral Y]
    [TopologicalSpace.NoetherianSpace Y] (g : Y ⟶ AffLine k) [LocallyOfFiniteType g]
    (hgen : g (genericPoint Y) = genericPoint (AffLine k))
    (hA : ∀ x : Y, x ≠ genericPoint Y → IsClosed {x}) : LocallyQuasiFinite g := by
  haveI : JacobsonSpace (AffLine k) := inferInstance
  have hcl : ∀ x : Y, x ≠ genericPoint Y → IsClosed {g x} := by
    intro x hx
    have := g.closePoints_subset_preimage_closedPoints (hA x hx)
    simpa [closedPoints] using this
  rw [locallyQuasiFinite_iff_finite_preimage_singleton]
  intro y
  by_cases hex : ∃ x, g x = y
  · obtain ⟨x0, hx0⟩ := hex
    by_cases h0 : x0 = genericPoint Y
    · subst h0
      refine (Set.finite_singleton (genericPoint Y)).subset ?_
      intro x hx
      by_contra hne
      have := hcl x hne
      rw [show g x = genericPoint (AffLine k) from hx.trans (hx0.symm.trans hgen)] at this
      exact not_isClosed_genericPoint_affLine k this
    · have hy : IsClosed {y} := hx0 ▸ hcl x0 h0
      refine finite_of_closed_points (hy.preimage g.continuous) fun x hx => hA x ?_
      rintro rfl
      have : y = genericPoint (AffLine k) := hx.symm.trans hgen
      exact not_isClosed_genericPoint_affLine k (this ▸ hy)
  · push Not at hex
    exact (Set.finite_empty).subset fun x hx => absurd hx (hex x)

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}
  {L : C.Modules} [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] {m₁ : ℕ}

theorem Pencil.locallyQuasiFinite_aux [IsProper fC]
    (hcurve : ∀ c : C, coheight c = 0 → height c = 1)
    {P : Pencil L m₁} (hP : P.Good fC) (c : C) (hc : coheight c = 0) :
    LocallyQuasiFinite (P.Yg fC c) := by
  haveI := Pencil.isIntegral_Y_aux hP c hc
  haveI := Pencil.noetherianSpace_Y (fC := fC) P c
  haveI : LocallyOfFiniteType (P.Yf fC c) := Pencil.locallyOfFiniteType_Yf P c
  haveI : LocallyOfFiniteType (P.Yg fC c) := by
    have h := Pencil.Yg_comp_toSpec' (fC := fC) P c
    haveI : LocallyOfFiniteType (P.Yg fC c ≫ AffLine.toSpec k) := by rw [h]; infer_instance
    exact locallyOfFiniteType_of_comp (P.Yg fC c) (AffLine.toSpec k)
  let j : P.Y c ⟶ C := ((Stacks.Chow.integralComponentAt c).subschemeι ⁻¹ᵁ P.U).ι ≫
    (Stacks.Chow.integralComponentAt c).subschemeι
  have hemb : Topology.IsEmbedding j :=
    (Stacks.Chow.integralComponentAt c).subschemeι.isClosedEmbedding.isEmbedding.comp
      (((Stacks.Chow.integralComponentAt c).subschemeι ⁻¹ᵁ P.U).ι.isOpenEmbedding.isEmbedding)
  refine locallyQuasiFinite_of_closed_points (P.Yg fC c) (Pencil.generic_aux hP c hc) ?_
  intro x hx
  refine isClosed_singleton_of_ne_genericPoint j hemb.injective (hcurve c hc) ?_ hx
  intro y
  have : j y ∈ closure {c} := by
    have h := Set.mem_range_self (f := (Stacks.Chow.integralComponentAt c).subschemeι)
      (((Stacks.Chow.integralComponentAt c).subschemeι ⁻¹ᵁ P.U).ι y)
    rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt] at h
    exact h
  exact specializes_iff_mem_closure.2 this

end KLOS.S893

end
