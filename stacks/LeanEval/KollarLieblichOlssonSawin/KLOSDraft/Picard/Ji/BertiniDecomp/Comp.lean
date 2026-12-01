module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.ZeroComponents
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Top
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.DimGe

set_option maxSynthPendingDepth 3

/-!
# Components of the zero locus of a nonzero section have dimension `dim X - 1`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Ji.Comp

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

theorem zeroLocus_eq_compl (s : Γ(L, ⊤)) : zeroLocus L s = (nonvanishingLocus L s)ᶜ := by
  ext x
  exact Jouanolou.Ratio.mem_zeroLocus_iff s x

theorem zeroLocus_zero : zeroLocus L (0 : Γ(L, ⊤)) = Set.univ := by
  rw [zeroLocus_eq_compl]; simp

/-- Every irreducible component of the zero locus of a nonzero section is the closure of a
point of coheight one, hence has dimension `dim X - 1`. -/
theorem comp_dim [IsIntegral X] [IsLocallyNoetherian X] [LocallyOfFiniteType f] [CompactSpace X]
    {s : Γ(L, ⊤)} (hs : s ≠ 0) {n : ℕ} (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    {C : Set X} (hC : Maximal (fun S : Set X => S ⊆ zeroLocus L s ∧ IsIrreducible S) C) :
    topologicalKrullDim C = ((n - 1 : ℕ) : WithBot ℕ∞) := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    ‹IsInvertibleModule X L›
  have hfin := KLOS.Gen.finite_coheight_one L s hs
  have hU := KLOS.Gen.zeroLocus_eq_iUnion L s hs
  obtain ⟨y, hy, hCy⟩ := Top.IsIrreducible.exists_subset_biUnion hfin
    (A := fun y => closure {y}) (fun y _ => isClosed_closure) hC.1.2 (by rw [← hU, ← zeroLocus_eq_compl]; exact hC.1.1)
  have hycl : closure {y} ⊆ zeroLocus L s := by
    refine (Jouanolou.Ratio.isClosed_zeroLocus s).closure_subset_iff.2
      (Set.singleton_subset_iff.2 ?_)
    rw [zeroLocus_eq_compl]; exact hy.2
  have hCeq : C = closure {y} := hCy.antisymm (hC.2 ⟨hycl, isIrreducible_singleton.closure⟩ hCy)
  have h1 := KLOS.height_add_coheight_eq (f := f) y
  rw [hn, hy.1] at h1
  have h2 : topologicalKrullDim C = ((Order.height y : ℕ∞) : WithBot ℕ∞) := by
    rw [hCeq]; exact topologicalKrullDim_closure_singleton_eq_height y
  have h3 : (n : ℕ∞) = Order.height y + 1 := by exact_mod_cast h1
  have hh : Order.height y ≠ ⊤ := fun e => by
    rw [e, top_add] at h3; exact ENat.coe_ne_top _ h3
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hh
  rw [← ha] at h3
  have h4 : n = a + 1 := by exact_mod_cast h3
  rw [h2, ← ha]
  rw [show a = n - 1 by omega]; rfl

/-- The zero locus of a nonzero section of an ample invertible module on a proper integral
`k`-scheme of dimension `n ≥ 2` has dimension exactly `n - 1`. -/
theorem dim_zeroLocus [IsIntegral X] [IsLocallyNoetherian X] [LocallyOfFiniteType f]
    [IsProper f] (hL : Scheme.Modules.IsAmple X L) {s : Γ(L, ⊤)} (hs : s ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) (hdim : topologicalKrullDim X = (n : WithBot ℕ∞)) :
    topologicalKrullDim (zeroLocus L s : Set X) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
  haveI : TopologicalSpace.NoetherianSpace X := Jouanolou.noetherianSpace_of_isProper (f := f)
  have hZcl := Jouanolou.Ratio.isClosed_zeroLocus s
  have hge : ((n - 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (zeroLocus L s : Set X) := by
    have hD : IsIrreducible (((⊥ : X.IdealSheafData).support : TopologicalSpace.Closeds X) :
        Set X) := by
      have : ((⊥ : X.IdealSheafData).support : Set X) = Set.univ := by simp
      rw [this]; exact IrreducibleSpace.isIrreducible_univ X
    have hsup : ((⊥ : X.IdealSheafData).support : Set X) = Set.univ := by simp
    have := Tuple.Proved.dim_inter_zeroLocus_ge (f := f) hL (⊥ : X.IdealSheafData) hD n
      (by omega) (by rw [hsup, (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq]; exact hdim) s
    rwa [hsup, Set.univ_inter] at this
  have hle : topologicalKrullDim (zeroLocus L s : Set X) < ((n - 1 + 1 : ℕ) : WithBot ℕ∞) := by
    by_contra hnot
    rw [not_lt] at hnot
    have hunion : (zeroLocus L s : Set X) = ⋃ C ∈ Top.Comps (zeroLocus L s), C := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨C, hC, hxC⟩ := Top.exists_comp_superset hZcl (Set.singleton_subset_iff.2 hx)
          isIrreducible_singleton
        exact Set.mem_biUnion hC (hxC rfl)
      · exact Set.iUnion₂_subset fun C hC => Top.Comps.subset hC
    rw [hunion] at hnot
    obtain ⟨C, hC, hle⟩ := Top.exists_le_dim_of_biUnion (Top.Comps.finite hZcl)
      (fun C hC => Top.Comps.isClosed hZcl hC) hnot
    rw [comp_dim (f := f) hs hdim hC] at hle
    have : n - 1 + 1 ≤ n - 1 := by exact_mod_cast hle
    omega
  exact le_antisymm (by
    by_contra hnot; rw [not_le] at hnot
    exact absurd (Top.succ_le_of_lt hnot) (not_le.2 hle)) hge

end KLOS.Ji.Comp

end
