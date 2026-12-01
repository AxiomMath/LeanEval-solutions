module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.CartierRestriction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.CycleCurves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RDZero
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Pos

set_option maxSynthPendingDepth 3

/-!
# A curve missing the base locus with `tDeg > 0` (book 6.4.2)

`exists_posTDeg_curve`: there is a curve `closure {c}` missing `B` with `tDeg 𝒟 c > 0`.

* `dim X = 1`: `c` the generic point.
* `dim X ≥ 2`: suppose all curves `c_i` of `cycle_curves` (for the generic point `z₀`, `s = d`)
  have `tDeg c_i = 0`.  Then `Phi(D, c_i) = 0` for almost all `D` (`phi_zero_of_tDeg_zero`), so by
  `cartier_restriction` `(N_D · c_i) = 0`; hence `m_D Phi(D, z₀) = (N_D · L^d · X) = n^{-d} Σ m_i (N_D · c_i) = 0`
  for almost all `D`.  But `Phi(D, z₀) > 0` (positivity of `deg_L` on the components of `D`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.RDD

open KLOS.Lift6410

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- `Phi(D, z₀) > 0` for the generic point `z₀` and a finite nonempty `D`. -/
theorem phi_generic_pos (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (D : Set (CodimOne X)) (hfin : D.Finite)
    (hne : D.Nonempty) : 0 < Phi k f L D (genericPoint X) := by
  haveI := hX.irreducible
  set z0 := genericPoint X with hz0
  have hcl : closure ({z0} : Set X) = Set.univ := (genericPoint_spec X).def
  have hsub : interComps D z0 ⊆ (fun y : CodimOne X => y.1) '' D := by
    intro w hw
    have hwS : w ∈ tSupp D := (hw.1.2 (subset_closure rfl)).2
    simp only [tSupp, Set.mem_iUnion] at hwS
    obtain ⟨y, hyD, hwy⟩ := hwS
    have hwy' : y.1 ⤳ w := specializes_iff_mem_closure.2 hwy
    have hP : IsIrreducible (closure {y.1}) ∧ closure {y.1} ⊆ closure ({z0} : Set X) ∩ tSupp D :=
      ⟨isIrreducible_singleton.closure, fun x hx => ⟨by rw [hcl]; trivial,
        Set.mem_iUnion₂.2 ⟨y, hyD, hx⟩⟩⟩
    have hle : closure ({w} : Set X) ≤ closure {y.1} :=
      closure_minimal (Set.singleton_subset_iff.2 hwy) isClosed_closure
    have h2 : closure {y.1} ≤ closure ({w} : Set X) := hw.2 hP hle
    have hwy2 : w ⤳ y.1 := specializes_iff_mem_closure.2 (h2 (subset_closure rfl))
    exact ⟨y, hyD, (hwy2.antisymm hwy').eq.symm⟩
  obtain ⟨y, hyD, hymax⟩ := hfin.exists_maximalFor (fun y : CodimOne X => closure {y.1}) D hne
  have hy : y.1 ∈ interComps D z0 := by
    refine ⟨⟨isIrreducible_singleton.closure, fun x hx => ⟨by rw [hcl]; trivial,
        Set.mem_iUnion₂.2 ⟨y, hyD, hx⟩⟩⟩, ?_⟩
    rintro S ⟨hSirr, hSsub⟩ hle
    obtain ⟨t, ht, hSt⟩ := (isIrreducible_iff_sUnion_isClosed.1 hSirr)
      (hfin.toFinset.image fun y' : CodimOne X => closure ({y'.1} : Set X))
      (by
        intro z hz
        simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hz
        obtain ⟨y', -, rfl⟩ := hz
        exact isClosed_closure)
      (by
        intro x hx
        have := (hSsub hx).2
        simp only [tSupp, Set.mem_iUnion] at this
        obtain ⟨y', hy'D, hxy'⟩ := this
        refine Set.mem_sUnion.2 ⟨closure {y'.1}, ?_, hxy'⟩
        simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image]
        exact ⟨y', hy'D, rfl⟩)
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] at ht
    obtain ⟨y', hy'D, rfl⟩ := ht
    exact hSt.trans (hymax hy'D (hle.trans hSt))
  have hIfin : (interComps D z0).Finite := (hfin.image _).subset hsub
  unfold Phi
  rw [finsum_mem_eq_finite_toFinset_sum _ hIfin]
  refine Finset.sum_pos (fun w _ => ?_) ⟨y.1, (hIfin.mem_toFinset).2 hy⟩
  exact_mod_cast DegFacts.cycleDegree_pos' hX L hL w


theorem height_genericPoint (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    [IrreducibleSpace X] : height (genericPoint X) = ((d + 1 : ℕ) : ℕ∞) := by
  have h := topologicalKrullDim_closure_singleton_eq_height (genericPoint X)
  have hcl : closure ({genericPoint X} : Set X) = Set.univ := (genericPoint_spec X).def
  rw [hcl] at h
  have h2 : topologicalKrullDim (Set.univ : Set X) = topologicalKrullDim X :=
    (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq
  rw [h2, hdX] at h
  exact_mod_cast h.symm

theorem generic_inGeneralPosition [IrreducibleSpace X] (𝒟 : Set (Set (CodimOne X))) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) (d : ℕ) (hd : 1 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ)) :
    InGeneralPosition 𝒟 B (genericPoint X) := by
  have hgenmax : coheight (genericPoint X) = 0 := by
    rw [Order.coheight_eq_zero]
    intro b hb
    exact Scheme.le_iff_specializes.2 ((genericPoint_spec X).specializes (Set.mem_univ b))
  refine ⟨fun _ D hD hz => ?_, fun b hb => ?_⟩
  · simp only [tSupp, Set.mem_iUnion] at hz
    obtain ⟨y, hyD, hzy⟩ := hz
    have h1 : y.1 ⤳ genericPoint X := specializes_iff_mem_closure.2 hzy
    have h2 : genericPoint X ⤳ y.1 := (genericPoint_spec X).specializes (Set.mem_univ _)
    have h3 : y.1 = genericPoint X := (h1.antisymm h2).eq
    have h4 : coheight y.1 = 1 := y.2
    rw [h3, hgenmax] at h4
    exact absurd h4 (by decide)
  · have hb2 : 2 ≤ coheight b := hB.codimTwo.2 b hb.2
    obtain ⟨p, hp0, hpl⟩ := Order.exists_series_of_le_coheight b (n := 2) (by exact_mod_cast hb2)
    have h01 := p.step ⟨0, by omega⟩
    have h12 := p.step ⟨1, by omega⟩
    have e0 : p.toFun (Fin.castSucc ⟨0, by omega⟩) = b := hp0
    set w := p.toFun (Fin.succ ⟨0, by omega⟩) with hw
    set p2 := p.toFun (Fin.succ ⟨1, by omega⟩) with hp2
    have e1 : p.toFun (Fin.castSucc ⟨1, by omega⟩) = w := rfl
    rw [e0] at h01
    rw [e1] at h12
    refine ⟨w, (genericPoint_spec X).specializes (Set.mem_univ _),
      Scheme.le_iff_specializes.1 (show b < w from h01).le, fun h => ?_, (show b < w from h01).ne'⟩
    have h3 : p2 ⤳ genericPoint X := by
      rw [← h]; exact Scheme.le_iff_specializes.1 (show w < p2 from h12).le
    have h4 : p2 = genericPoint X := (h3.antisymm ((genericPoint_spec X).specializes (Set.mem_univ _))).eq
    have h12' : w < p2 := h12
    exact h12'.ne (by rw [h, ← h4])

/-- `dim X ≥ 2`. -/
theorem exists_posTDeg_curve_of_one_le (hX : NPVar X k f) (d : ℕ) (hd : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L)
    (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) (hinf : (Set.univ : Set 𝒟).Infinite) :
    ∃ c : X, IsCurvePt c ∧ Disjoint (closure {c}) B ∧ 0 < tDeg 𝒟 c := by
  haveI := hX.irreducible
  by_contra hcon
  push Not at hcon
  have hz : ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B → tDeg 𝒟 c = 0 :=
    fun c h1 h2 => nonpos_iff_eq_zero.1 (hcon c h1 h2)
  set z0 := genericPoint X with hz0
  have hz0h : height z0 = ((d + 1 : ℕ) : ℕ∞) := height_genericPoint d hdX
  have hGP0 : InGeneralPosition 𝒟 B z0 := generic_inGeneralPosition 𝒟 B hB d hd hdX
  obtain ⟨n, ι, hι, c, m, hn, hcurv, hcyc⟩ :=
    CC.cycle_curves_of_step hX L hL 𝒟 hQ B hB d hd z0 hz0h
      (hGP0.1 (by rw [hz0h]; exact_mod_cast (by omega : 1 ≤ d + 1))) hGP0.2
  obtain ⟨N, mm, hmm, hCR⟩ := CR.cartier_restriction_of_nodes hX L 𝒟 hQ B hB
  have hh : ∀ i, height (c i) = ((0 + 1 : ℕ) : ℕ∞) := fun i => by
    have := (hcurv i).1
    simpa [IsCurvePt] using this
  choose Ex hExfin hEx using fun i => hCR 0 (c i) (hh i) (hcurv i).2.2
  choose Ex' hExfin' hEx' using fun i =>
    RD.phi_zero_of_tDeg_zero hX L 𝒟 B hB (c i) (hcurv i).1 (hcurv i).2.1 (hz (c i) (hcurv i).1 (hcurv i).2.1)
  obtain ⟨Ex0, hEx0fin, hEx0⟩ := hCR d z0 hz0h hGP0
  have hfin : (Ex0 ∪ ⋃ i, (Ex i ∪ Ex' i)).Finite :=
    hEx0fin.union (Set.finite_iUnion fun i => (hExfin i).union (hExfin' i))
  obtain ⟨D, -, hD⟩ := hinf.exists_notMem_finite hfin
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hD
  have h1 := hEx0 D hD.1
  have hzero : ∀ i, mixedDeg k f (N D).M L (c i) 0 = 0 := by
    intro i
    have h2 := hEx i D (hD.2 i).1
    rw [hEx' i D (hD.2 i).2, mul_zero] at h2
    exact_mod_cast h2.symm
  have h3 := hcyc (N D)
  rw [Finset.sum_eq_zero fun i _ => by rw [hzero i, mul_zero]] at h3
  have h4 : mixedDeg k f (N D).M L z0 d = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (pow_ne_zero _ (by exact_mod_cast hn.ne'))
    · exact h
  rw [h4, Int.cast_zero] at h1
  have hpos := phi_generic_pos hX L hL D.1 (hB.finite_nonempty D.1 D.2).1 (hB.finite_nonempty D.1 D.2).2
  have hmpos : (0 : ℝ) < mm D := by exact_mod_cast hmm D
  exact absurd h1 (mul_pos hmpos hpos).ne'

/-- `dim X = 1`: the generic point is the curve. -/
theorem exists_posTDeg_curve_zero (hdX : topologicalKrullDim X = (0 + 1 : ℕ))
    [IrreducibleSpace X] (𝒟 : Set (Set (CodimOne X))) (B : Set X) (hB : IsTPencilWith 𝒟 B)
    (hne : 𝒟.Nonempty) :
    ∃ c : X, IsCurvePt c ∧ Disjoint (closure {c}) B ∧ 0 < tDeg 𝒟 c := by
  set z0 := genericPoint X with hz0
  have hz0h : height z0 = 1 := by
    have := height_genericPoint (X := X) 0 hdX
    simpa using this
  have hcl : closure ({z0} : Set X) = Set.univ := (genericPoint_spec X).def
  have hle : ∀ x : X, x ≤ z0 := fun x =>
    Scheme.le_iff_specializes.2 ((genericPoint_spec X).specializes (Set.mem_univ x))
  refine ⟨z0, hz0h, ?_, ?_⟩
  · rw [hcl, Set.univ_disjoint]
    refine Set.eq_empty_of_forall_notMem fun b hb => ?_
    have hb2 : 2 ≤ coheight b := hB.codimTwo.2 b hb
    obtain ⟨p, hp0, hpl⟩ := Order.exists_series_of_le_coheight b (n := 2) (by exact_mod_cast hb2)
    have := Order.length_le_height (p := p) (x := z0) (hle _)
    rw [hpl, hz0h] at this
    exact absurd this (by decide)
  · obtain ⟨D, hD⟩ := hne
    obtain ⟨hDfin, hDne⟩ := hB.finite_nonempty D hD
    have hpt : ∀ y : CodimOne X, closure ({y.1} : Set X) = {y.1} := by
      intro y
      have hy1 : coheight y.1 = 1 := y.2
      have hyne : y.1 ≠ z0 := by
        intro h
        have h0 : coheight z0 = 0 := Order.coheight_eq_zero.2 (fun b _ => hle b)
        rw [h, h0] at hy1
        exact absurd hy1 (by decide)
      have hlt : y.1 < z0 := lt_of_le_not_ge (hle _) (fun h => hyne ((Scheme.le_iff_specializes.1 h).antisymm (Scheme.le_iff_specializes.1 (hle y.1))).eq)
      have hh : height y.1 = 0 := by
        have := Order.height_add_one_le hlt
        rw [hz0h] at this
        have h2 : height y.1 + 1 ≤ 0 + 1 := by simpa using this
        exact nonpos_iff_eq_zero.1 ((ENat.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤)).1 h2)
      have hmin : IsMin y.1 := Order.height_eq_zero.1 hh
      ext s
      constructor
      · intro hs
        have hsy : s ≤ y.1 := Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 hs)
        exact ((Scheme.le_iff_specializes.1 (hmin hsy)).antisymm (Scheme.le_iff_specializes.1 hsy)).eq
      · rintro rfl; exact subset_closure rfl
    have hsupp : tSupp D = (fun y : CodimOne X => y.1) '' D := by
      ext x
      simp only [tSupp, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨y, hy, hx⟩
        rw [hpt y] at hx
        exact ⟨y, hy, hx.symm⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, subset_closure rfl⟩
    have hfin : (closure ({z0} : Set X) ∩ tSupp D).Finite := by
      rw [hcl, Set.univ_inter, hsupp]; exact hDfin.image _
    have hmem : (closure ({z0} : Set X) ∩ tSupp D).Nonempty := by
      rw [hcl, Set.univ_inter, hsupp]; exact hDne.image _
    unfold tDeg
    refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun D (_ : D ∈ 𝒟) =>
      if (closure ({z0} : Set X) ∩ tSupp D).Finite
      then (closure ({z0} : Set X) ∩ tSupp D).encard else 0) D hD)
    simp only [hfin, if_true]
    exact Set.encard_pos.2 hmem

/-- There is a curve missing `B` with `tDeg > 0`, given infinitely many members. -/
theorem exists_posTDeg_curve (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L)
    (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) (hinf : (Set.univ : Set 𝒟).Infinite) :
    ∃ c : X, IsCurvePt c ∧ Disjoint (closure {c}) B ∧ 0 < tDeg 𝒟 c := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · haveI := hX.irreducible
    obtain ⟨D, -⟩ := hinf.nonempty
    exact exists_posTDeg_curve_zero hdX 𝒟 B hB ⟨D.1, D.2⟩
  · exact exists_posTDeg_curve_of_one_le hX d hd hdX L hL 𝒟 hQ B hB hinf

end KLOS.Lift6410.RDD

end
