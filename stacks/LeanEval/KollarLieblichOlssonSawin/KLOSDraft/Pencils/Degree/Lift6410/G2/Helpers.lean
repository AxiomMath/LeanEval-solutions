module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RestrictionLeaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.IrredProofs.Affine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.FibreCartier

set_option maxSynthPendingDepth 3

/-!
# G2: topological helpers (heights, base locus, finiteness of exceptional sets)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.G2

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem lt_of_specializes_ne' {a b : X} (h : b ⤳ a) (hne : a ≠ b) : a < b :=
  lt_of_le_not_ge (Scheme.le_iff_specializes.2 h) fun h' =>
    hne ((h.antisymm (Scheme.le_iff_specializes.1 h')).eq.symm)

/-- A point `w` of height `s` in `closure {z} ∩ closure {y}` (`z` of height `s + 1`,
`z ∉ closure {y}`) is the generic point of a component of the intersection. -/
theorem maximal_closure_of_height (s : ℕ) (z w y : X) (hz : height z = ((s + 1 : ℕ) : ℕ∞))
    (hwh : height w = (s : ℕ∞)) (hwz : w ∈ closure ({z} : Set X)) (hwy : w ∈ closure ({y} : Set X))
    (hzy : z ∉ closure ({y} : Set X)) :
    Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ closure ({z} : Set X) ∩ closure ({y} : Set X))
      (closure ({w} : Set X)) := by
  refine ⟨⟨isIrreducible_singleton.closure, ?_⟩, fun T ⟨hTirr, hTsub⟩ hle => ?_⟩
  · exact Set.subset_inter (closure_minimal (Set.singleton_subset_iff.2 hwz) isClosed_closure)
      (closure_minimal (Set.singleton_subset_iff.2 hwy) isClosed_closure)
  · have hcl : closure T ⊆ closure ({z} : Set X) ∩ closure ({y} : Set X) :=
      closure_minimal hTsub (isClosed_closure.inter isClosed_closure)
    obtain ⟨t, ht⟩ := QuasiSober.sober hTirr.closure isClosed_closure
    have htT : t ∈ closure T := ht.mem
    have hwT : w ∈ closure T := subset_closure (hle (subset_closure rfl))
    have htz : t ∈ closure ({z} : Set X) := (hcl htT).1
    have hty : t ∈ closure ({y} : Set X) := (hcl htT).2
    have hwt : t ⤳ w := specializes_iff_mem_closure.2 (by rw [ht.def]; exact hwT)
    have htne : t ≠ z := by rintro rfl; exact hzy hty
    have hlt : t < z := lt_of_specializes_ne' (specializes_iff_mem_closure.2 htz) htne
    have h1 := Order.height_add_one_le hlt
    rw [hz] at h1
    have hwt' : w = t := by
      by_contra hne
      have hlt2 : w < t := lt_of_specializes_ne' hwt hne
      have h2 := Order.height_add_one_le hlt2
      rw [hwh] at h2
      have h4 : (s : ℕ∞) + 1 + 1 ≤ ((s + 1 : ℕ) : ℕ∞) := le_trans (by gcongr) h1
      norm_cast at h4
      omega
    intro x hx
    have hx' : x ∈ closure T := subset_closure hx
    rw [← ht.def, ← hwt'] at hx'
    exact hx'

/-- The points of height `s` of `closure {z} ∖ U` (`z ∈ U` of height `s + 1`) are finitely many:
they are the generic points of irreducible components of the proper closed subset
`closure {z} ∖ U` of `closure {z}`, which have height `≤ s`. -/
theorem finite_height_compl [TopologicalSpace.NoetherianSpace X] (s : ℕ) (z : X)
    (hz : height z = ((s + 1 : ℕ) : ℕ∞)) (U : X.Opens) (hzU : z ∈ U) :
    {w : X | height w = (s : ℕ∞) ∧ w ∈ closure ({z} : Set X) ∧ w ∉ U}.Finite := by
  set C : Set X := closure ({z} : Set X) ∩ (U : Set X)ᶜ with hCdef
  have hC : IsClosed C := isClosed_closure.inter U.isOpen.isClosed_compl
  haveI : TopologicalSpace.NoetherianSpace C := TopologicalSpace.NoetherianSpace.set C
  have hfin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := C)
  let g : X → Set C := fun y => Subtype.val ⁻¹' closure {y}
  refine Set.Finite.of_injOn (f := g) (t := irreducibleComponents C) ?_ ?_ hfin
  · rintro w ⟨hwh, hwz, hwU⟩
    have hwC : w ∈ C := ⟨hwz, hwU⟩
    have hgw : g w = closure {(⟨w, hwC⟩ : C)} := by
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      simp [g]
    refine ⟨hgw ▸ isIrreducible_singleton.closure, fun t ht hgt => ?_⟩
    have ht' : IsIrreducible (Subtype.val '' t) := ht.image _ continuous_subtype_val.continuousOn
    obtain ⟨z', hz'⟩ := QuasiSober.sober ht'.closure isClosed_closure
    have hz'C : z' ∈ C := by
      have : z' ∈ closure (Subtype.val '' t) := hz'.mem
      exact closure_minimal (by rintro _ ⟨v, -, rfl⟩; exact v.2) hC this
    have hwt : w ∈ Subtype.val '' t := ⟨⟨w, hwC⟩, hgt (subset_closure rfl), rfl⟩
    have hz'w : z' ⤳ w := by
      rw [specializes_iff_mem_closure, hz'.def]
      exact subset_closure hwt
    have hz'z : z' ∈ closure ({z} : Set X) := hz'C.1
    have hne : z' ≠ z := by rintro rfl; exact hz'C.2 hzU
    have hlt : z' < z := lt_of_specializes_ne' (specializes_iff_mem_closure.2 hz'z) hne
    have h1 := Order.height_add_one_le hlt
    rw [hz] at h1
    have hzw : z' = w := by
      by_contra hne2
      have hlt2 : w < z' := lt_of_specializes_ne' hz'w (Ne.symm hne2)
      have h2 := Order.height_add_one_le hlt2
      rw [hwh] at h2
      have h4 : (s : ℕ∞) + 1 + 1 ≤ ((s + 1 : ℕ) : ℕ∞) := le_trans (by gcongr) h1
      norm_cast at h4
      omega
    intro v hv
    have h5 : (v : X) ∈ closure {z'} := by
      rw [hz'.def]
      exact subset_closure ⟨v, hv, rfl⟩
    rw [hzw] at h5
    exact h5
  · rintro w ⟨-, hwz, hwU⟩ w' ⟨-, hwz', hwU'⟩ h
    have hwC : w ∈ C := ⟨hwz, hwU⟩
    have hwC' : w' ∈ C := ⟨hwz', hwU'⟩
    have h1 : w ∈ closure {w'} := by
      have : (⟨w, hwC⟩ : C) ∈ g w := subset_closure rfl
      rw [h] at this
      exact this
    have h2 : w' ∈ closure {w} := by
      have : (⟨w', hwC'⟩ : C) ∈ g w' := subset_closure rfl
      rw [← h] at this
      exact this
    exact ((specializes_iff_mem_closure.mpr h1).antisymm (specializes_iff_mem_closure.mpr h2)).eq.symm

/-- Only finitely many vertical prime divisors pass through a given finite set of points outside
the base locus. -/
theorem finite_vertical_through [IsNormal X] (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) (W : Set X) (hW : W.Finite) :
    {y : CodimOne X | pVertical f F y ∧ ∃ w ∈ W, w ∈ closure ({y.1} : Set X) ∧ w ∉ pBase f F}.Finite := by
  have : {y : CodimOne X | pVertical f F y ∧ ∃ w ∈ W, w ∈ closure ({y.1} : Set X) ∧
      w ∉ pBase f F} ⊆ ⋃ w ∈ W, {y : CodimOne X | pVertical f F y ∧ w ∈ closure ({y.1} : Set X) ∧
      w ∉ pBase f F} := by
    rintro y ⟨hy, w, hw, hwy, hwB⟩
    exact Set.mem_biUnion hw ⟨hy, hwy, hwB⟩
  refine Set.Finite.subset (hW.biUnion fun w _ => ?_) this
  by_cases hex : ∃ y0 : CodimOne X, pVertical f F y0 ∧ w ∈ closure ({y0.1} : Set X) ∧ w ∉ pBase f F
  · obtain ⟨y0, hy0, hwy0, hwB⟩ := hex
    refine (finite_pComponents hX F hF hy0).subset ?_
    rintro y ⟨hy, hwy, -⟩
    refine ⟨hy, ?_⟩
    by_contra hne
    apply hwB
    rw [← pFibre_inter_eq_pBase hX F hF hy0 hy (fun h => hne h.symm)]
    letI := functionFieldAlgebra f
    exact ⟨KLOS.Pdeg.mem_pencilFibre_of_mem_closure F hwy0, KLOS.Pdeg.mem_pencilFibre_of_mem_closure F hwy⟩
  · push Not at hex
    refine Set.Finite.subset (Set.finite_empty : (∅ : Set (CodimOne X)).Finite) ?_
    rintro y ⟨hy, hwy, hwB⟩
    exact absurd (hex y hy hwy) hwB

/-- A point `w` of height `s` in `closure {z}`, `z` of height `s + 1`, lies outside the base locus
if `closure {z}` meets the base locus in codimension `≥ 2`. -/
theorem notMem_pBase_of_height (F : PencilField f) (s : ℕ) (z w : X)
    (hz : height z = ((s + 1 : ℕ) : ℕ∞)) (hwh : height w = (s : ℕ∞)) (hwz : w ∈ closure ({z} : Set X))
    (hzB : ∀ b ∈ closure ({z} : Set X) ∩ pBase f F, ∃ w' : X, z ⤳ w' ∧ w' ⤳ b ∧ w' ≠ z ∧ w' ≠ b) :
    w ∉ pBase f F := by
  intro hwB
  obtain ⟨w', hzw', hw'w, hne1, hne2⟩ := hzB w ⟨hwz, hwB⟩
  have h1 : w < w' := lt_of_specializes_ne' hw'w (Ne.symm hne2)
  have h2 : w' < z := lt_of_specializes_ne' hzw' hne1
  have h5 := Order.height_add_one_le h1
  have h6 := Order.height_add_one_le h2
  rw [hwh] at h5
  rw [hz] at h6
  have h7 : (s : ℕ∞) + 1 + 1 ≤ ((s + 1 : ℕ) : ℕ∞) := le_trans (by gcongr) h6
  norm_cast at h7
  omega

end KLOS.Lift6410.G2

end
