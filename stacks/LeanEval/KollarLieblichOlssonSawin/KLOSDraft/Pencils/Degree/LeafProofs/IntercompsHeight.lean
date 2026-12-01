module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.CartierCut
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Height

set_option maxSynthPendingDepth 3

/-!
# `interComps_height` (book 6.4.10, claim (L3)), proof (cluster P-deg)

For an irreducible fibre `D = {y}` with `[y]` `ℚ`-Cartier (the fibre divisor is `e [y]`,
`e ≥ 1`) the components of `closure z ∩ closure y` have codimension one in `closure z`
(`CartierCut.dimClosureAt_succ_of_cartier_cut`).  The exceptional set consists of the
members lying over the finitely many reducible fibres (`finite_reducible`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pdeg

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

section Mult

variable [IsNormal X] [Algebra k X.functionField]

theorem fibreMult_set_nonempty (F : IntermediateField k X.functionField) {y : CodimOne X}
    (hy : IsVertical F y) : {n : ℕ | 0 < n ∧ ∃ g ∈ F, g ≠ 0 ∧ X.ord g y.1 = n}.Nonempty := by
  unfold IsVertical pencilRing at hy
  have : ∃ a ∈ F, a ∉ (algebraMap (X.presheaf.stalk y.1) X.functionField).range := by
    by_contra h
    push Not at h
    apply hy
    exact inf_eq_left.2 fun a ha => h a ha
  obtain ⟨a, haF, har⟩ := this
  have ha0 : a ≠ 0 := fun h => har (h ▸ Subring.zero_mem _)
  have hneg : X.ord a y.1 < 0 := by
    by_contra h
    exact har ((Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 ha0).2 (not_lt.1 h))
  refine ⟨(-X.ord a y.1).toNat, ⟨by omega, a⁻¹, F.inv_mem haF, inv_ne_zero ha0, ?_⟩⟩
  rw [KLOS.ord_inv ha0]
  omega

/-- A vertical divisor has positive fibre multiplicity. -/
theorem fibreMult_pos (F : IntermediateField k X.functionField) {y : CodimOne X}
    (hy : IsVertical F y) : 0 < fibreMult F y :=
  (Nat.sInf_mem (fibreMult_set_nonempty F hy)).1

theorem exists_ord_eq_fibreMult (F : IntermediateField k X.functionField) {y : CodimOne X}
    (hy : IsVertical F y) : ∃ g ∈ F, g ≠ 0 ∧ X.ord g y.1 = fibreMult F y :=
  (Nat.sInf_mem (fibreMult_set_nonempty F hy)).2

theorem fibreMult_le (F : IntermediateField k X.functionField) {y : CodimOne X}
    {a : X.functionField} (haF : a ∈ F) (ha0 : a ≠ 0) (hpos : 0 < X.ord a y.1) :
    (fibreMult F y : ℤ) ≤ X.ord a y.1 := by
  have : (X.ord a y.1).toNat ∈ {n : ℕ | 0 < n ∧ ∃ g ∈ F, g ≠ 0 ∧ X.ord g y.1 = n} :=
    ⟨by omega, a, haF, ha0, by omega⟩
  have := Nat.sInf_le this
  unfold fibreMult
  omega

end Mult

section Main

variable [IsProper f]

theorem interComps_height_aux (hX : NPVar X k f) (𝒟 : Set (Set (CodimOne X)))
    (hQ : IsQCartierPencilCof f 𝒟) (B : Set X) (hB : IsTPencilWith 𝒟 B) :
    ∃ Ex : Set 𝒟, Ex.Finite ∧ ∀ D : 𝒟, D ∉ Ex → ∀ (s : ℕ) (z : X), 1 ≤ s →
      height z = ((s + 1 : ℕ) : ℕ∞) → InGeneralPosition 𝒟 B z →
        ∀ w ∈ interComps D.1 z, height w = (s : ℕ∞) := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : LocallyOfFiniteType f := inferInstance
  letI := functionFieldAlgebra f
  obtain ⟨F, hF1, hFrc, rfl, hfib⟩ := hQ
  have hfin := finite_reducible hX F hF1 hFrc
  set M : CodimOne X → Set (CodimOne X) := fun y =>
    {y' | IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1 ∧
      connectedComponentIn (pencilFibre F y \ pencilBase F) y'.1 =
        connectedComponentIn (pencilFibre F y \ pencilBase F) y.1} with hM
  refine ⟨{D | D.1 ∈ M '' {y | pVertical f F y ∧ ¬ (pComponents f F y).Subsingleton}} ∪
    {D | D.1 ∈ (fun y0 : CodimOne X => ({y0} : Set (CodimOne X))) ''
      {y | IsVertical F y ∧ ¬ IsQCartier (fibreDiv F y)}}, ?_, ?_⟩
  · exact ((hfin.image M).preimage Subtype.val_injective.injOn).union
      ((hfib.image _).preimage Subtype.val_injective.injOn)
  · rintro ⟨D, hD⟩ hDex s z hs hz hGP w hw
    obtain ⟨y, hyv, rfl⟩ := hD
    have hsub : (pComponents f F y).Subsingleton := by
      by_contra h
      exact hDex (Or.inl ⟨y, ⟨hyv, h⟩, rfl⟩)
    have hDmem : M y ∈ algTPencil F := ⟨y, hyv, rfl⟩
    obtain ⟨y0, hy0⟩ := (hB.finite_nonempty _ hDmem).2
    have hy0c : y0 ∈ pComponents f F y := ⟨hy0.1, hy0.2.1⟩
    have hy0v : IsVertical F y0 := hy0.1
    have hMeq : M y = {y0} := by
      ext y'
      constructor
      · intro hy'
        exact hsub ⟨hy'.1, hy'.2.1⟩ hy0c
      · intro hy'
        rw [Set.mem_singleton_iff] at hy'
        rw [hy']; exact hy0
    have htS : tSupp (M y) = closure {y0.1} := by
      rw [hMeq]; simp [tSupp]
    have hfd : ∀ y' : CodimOne X, fibreDiv F y0 y' = if y' = y0 then (fibreMult F y0 : ℤ) else 0 := by
      intro y'
      unfold fibreDiv
      by_cases h : y' = y0
      · subst h; simp [hy0v]
      · have : ¬ (IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y0.1) := by
          rintro ⟨h1, h2⟩
          exact h (hsub ⟨h1, h2.trans hy0.2.1⟩ hy0c)
        simp [this, h]
    have hepos := fibreMult_pos F hy0v
    obtain ⟨m, hm, hcart⟩ : IsQCartier (fibreDiv F y0) := by
      by_contra hbad
      exact hDex (Or.inr ⟨y0, ⟨hy0v, hbad⟩, hMeq.symm⟩)
    have hw' := hw
    obtain ⟨hwirr, hwsub⟩ := hw.1
    have hwmem : w ∈ closure ({z} : Set X) ∩ tSupp (M y) := hwsub (subset_closure rfl)
    rw [htS] at hwmem
    have hzw : z ⤳ w := specializes_iff_mem_closure.2 hwmem.1
    have hyw : y0.1 ⤳ w := specializes_iff_mem_closure.2 hwmem.2
    have hzy : ¬ y0.1 ⤳ z := by
      intro h
      apply hGP.1 (by rw [hz]; exact_mod_cast Nat.le_add_left 1 s) (M y) hDmem
      rw [htS]; exact specializes_iff_mem_closure.1 h
    have hmax : ∀ v : X, v ⤳ w → z ⤳ v → y0.1 ⤳ v → v = w := by
      intro v hvw hzv hyv'
      have hv1 : closure ({v} : Set X) ⊆ closure ({z} : Set X) ∩ tSupp (M y) := by
        rw [htS]
        exact Set.subset_inter
          (closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hzv))
            isClosed_closure)
          (closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hyv'))
            isClosed_closure)
      have hle : closure ({w} : Set X) ≤ closure ({v} : Set X) :=
        closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hvw))
          isClosed_closure
      have := hw'.2 ⟨isIrreducible_singleton.closure, hv1⟩ hle
      have hwv : w ⤳ v := specializes_iff_mem_closure.2 (this (subset_closure rfl))
      exact (hvw.antisymm hwv).eq
    have key := dimClosureAt_succ_of_cartier_cut k f w z y0.1 y0.2 (m * fibreMult F y0)
      (Nat.mul_pos hm hepos) ?_ hzw hyw hzy hmax
    · unfold Stacks.Algebraization.dimClosureAt at key
      rw [KLOS.DegFacts.dim_closure_eq_height, KLOS.DegFacts.dim_closure_eq_height, hz] at key
      have key' : ((height w + 1 : ℕ∞) : WithBot ℕ∞) = (((s + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
        rw [← key]; rfl
      have := WithBot.coe_injective key'
      have h2 : height w + 1 = (s : ℕ∞) + 1 := by rw [this]; push_cast; rfl
      exact (ENat.add_left_injective_of_ne_top (by simp)) h2
    · obtain ⟨g, hg0, hg⟩ := hcart w
      refine ⟨g, hg0, fun y' hc hyw' => ?_⟩
      have := hg ⟨y', hc⟩ (specializes_iff_mem_closure.1 hyw')
      rw [this]
      simp only [Pi.smul_apply, hfd]
      by_cases h : y' = y0.1
      · subst h; simp [Nat.cast_mul, smul_eq_mul]
      · have h' : (⟨y', hc⟩ : CodimOne X) ≠ y0 := fun e => h (congrArg Subtype.val e)
        simp [h, h']

end Main

end KLOS.Pdeg

end
