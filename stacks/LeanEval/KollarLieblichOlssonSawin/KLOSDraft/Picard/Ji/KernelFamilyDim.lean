module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelBertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Comp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.DimGe
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.VanishAt

set_option maxSynthPendingDepth 3

/-!
# Lower bound on the dimension of a base point free linear system

If `W ⊆ Γ(X, L)` is a base point free finite-dimensional linear system of an ample invertible module
on an irreducible proper `k`-scheme of dimension `n`, then `n + 1 ≤ dim W`.  Proof: induction on the
dimension `d` of an irreducible closed subset `D`, showing `d + 1 + dim K_D ≤ dim W`, where
`K_D ⊆ W` is the subspace of sections vanishing on `D`: pick `w ∈ W ∖ K_D`; a component `D'` of
`D ∩ Z(w)` has dimension `≥ d - 1` (`dim_inter_zeroLocus_ge`) and `K_D ⊊ K_{D'}`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Ji.Fam

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

/-- The subspace of members of `W` vanishing on `D`. -/
def kerOn (W : KLOS.Bertini.LinSys f L) (D : Set X) : Submodule k W :=
  ⨅ x ∈ D, (Red.vanishAt f (L := L) x).comap W.subtype

theorem mem_kerOn {W : KLOS.Bertini.LinSys f L} {D : Set X} {w : W} :
    w ∈ kerOn W D ↔ ∀ x ∈ D, x ∈ KLOS.Bertini.zeroLocus L (sec w) := by
  simp only [kerOn, Submodule.mem_iInf, Submodule.mem_comap, Submodule.subtype_apply]
  refine forall₂_congr fun x _ => ?_
  exact Red.mem_vanishAt_iff f x (w : Stacks.Bertini.globalSections k f L)

theorem kerOn_anti {W : KLOS.Bertini.LinSys f L} {D D' : Set X} (h : D' ⊆ D) : kerOn W D ≤ kerOn W D' :=
  fun _ hw => mem_kerOn.2 fun x hx => mem_kerOn.1 hw x (h hx)

theorem exists_nat_of_bounds {x : WithBot ℕ∞} {a n : ℕ} (h1 : (a : WithBot ℕ∞) ≤ x)
    (h2 : x ≤ (n : WithBot ℕ∞)) : ∃ e : ℕ, x = (e : WithBot ℕ∞) ∧ a ≤ e := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h1 (by simp)
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      have h3 : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := h2
      have h4 := WithBot.coe_le_coe.1 h3
      exact absurd (top_le_iff.1 h4) (by simp)
    | coe e =>
      refine ⟨e, rfl, ?_⟩
      exact_mod_cast h1

theorem finrank_ge_of_baseFree [IsProper f] [IrreducibleSpace X]
    (hL : Scheme.Modules.IsAmple X L) (W : KLOS.Bertini.LinSys f L) [FiniteDimensional k W]
    (hW : IsBaseFree W) {n : ℕ} (hdim : topologicalKrullDim X = (n : WithBot ℕ∞)) :
    n + 1 ≤ Module.finrank k W := by
  haveI := Jouanolou.noetherianSpace_of_isProper (f := f)
  have exists_out : ∀ D : Set X, D.Nonempty → ∃ w : W, w ∉ kerOn W D := by
    rintro D ⟨x, hx⟩
    obtain ⟨s, hs, hxs⟩ := hW x
    exact ⟨⟨s, hs⟩, fun h => hxs (mem_kerOn.1 h x hx)⟩
  have key : ∀ d : ℕ, ∀ D : Set X, IsClosed D → IsIrreducible D →
      (d : WithBot ℕ∞) ≤ topologicalKrullDim D →
      d + 1 + Module.finrank k (kerOn W D) ≤ Module.finrank k W := by
    intro d
    induction d with
    | zero =>
      intro D hD hirr _
      obtain ⟨w, hw⟩ := exists_out D hirr.nonempty
      have hlt : kerOn W D < ⊤ := lt_top_iff_ne_top.2 fun h => hw (h ▸ Submodule.mem_top)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      simp only [finrank_top] at this
      omega
    | succ d ih =>
      intro D hD hirr hd
      have hle : topologicalKrullDim D ≤ (n : WithBot ℕ∞) :=
        (topologicalKrullDim_subspace_le X D).trans hdim.le
      obtain ⟨e, he, hde⟩ := exists_nat_of_bounds (a := d + 1) hd hle
      obtain ⟨w, hw⟩ := exists_out D hirr.nonempty
      set I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal
        (⟨D, hD⟩ : TopologicalSpace.Closeds X) with hI
      have hIs : ((I.support : TopologicalSpace.Closeds X) : Set X) = D := by
        rw [hI, Scheme.IdealSheafData.coe_support_vanishingIdeal]
        simpa using hD.closure_eq
      have h1 := Tuple.Proved.dim_inter_zeroLocus_ge f hL I (by rw [hIs]; exact hirr) e (by omega)
        (by rw [hIs]; exact he) (sec w)
      rw [hIs] at h1
      set Z : Set X := D ∩ KLOS.Bertini.zeroLocus L (sec w) with hZ
      have hZcl : IsClosed Z := hD.inter (Jouanolou.Ratio.isClosed_zeroLocus _)
      have hunion : Z = ⋃ C ∈ Top.Comps Z, C := by
        apply Set.Subset.antisymm
        · intro x hx
          obtain ⟨C, hC, hxC⟩ := Top.exists_comp_superset hZcl (Set.singleton_subset_iff.2 hx)
            isIrreducible_singleton
          exact Set.mem_biUnion hC (hxC rfl)
        · exact Set.iUnion₂_subset fun C hC => Top.Comps.subset hC
      have h2 : (d : WithBot ℕ∞) ≤ topologicalKrullDim (⋃ C ∈ Top.Comps Z, C : Set X) := by
        rw [← hunion]
        refine le_trans ?_ h1
        have : d ≤ e - 1 := by omega
        exact_mod_cast this
      obtain ⟨C, hC, hdC⟩ := Top.exists_le_dim_of_biUnion (Top.Comps.finite hZcl)
        (fun C hC => Top.Comps.isClosed hZcl hC) h2
      have hCD : C ⊆ D := (Top.Comps.subset hC).trans Set.inter_subset_left
      have hCw : w ∈ kerOn W C := mem_kerOn.2 fun x hx => (Top.Comps.subset hC hx).2
      have hlt : kerOn W D < kerOn W C :=
        lt_of_le_of_ne (kerOn_anti hCD) fun h => hw (h ▸ hCw)
      have h3 := Submodule.finrank_lt_finrank_of_lt hlt
      have h4 := ih C (Top.Comps.isClosed hZcl hC) (Top.Comps.irreducible hC) hdC
      omega
  have := key n Set.univ isClosed_univ (IrreducibleSpace.isIrreducible_univ X)
    (by rw [(Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq, hdim])
  omega

end KLOS.Ji.Fam

end
