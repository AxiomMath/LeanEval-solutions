module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceBaseTop
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Step
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.ClosedPointCodimension

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Core of the base-locus leaf: finite bad set, private base points

Everything is on a single surface `S` (integral, noetherian, of dimension `≤ 2`) with an invertible
sheaf `L` such that every section of `L` vanishes somewhere on every curve `closure {a}`
(`a` of codimension one; this is the ampleness input, leaf `curve_zero_of_ample`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Order

universe u

namespace KLOS.Lsim.Dense

section Core

variable {S : Scheme.{u}}

theorem lt_of_spec_ne {a y : S} (hy : a ⤳ y) (hne : y ≠ a) : y < a :=
  lt_of_le_not_ge (Scheme.le_iff_specializes.2 hy) (fun h =>
    hne (inseparable_iff_specializes_and.mpr ⟨hy, Scheme.le_iff_specializes.1 h⟩).eq.symm)

/-- On a scheme of dimension `≤ 2`, a proper specialization of a point of codimension one is
closed. -/
theorem isClosed_of_spec_codimOne (hdim : topologicalKrullDim S ≤ 2) {a y : S}
    (ha : coheight a = 1) (hy : a ⤳ y) (hne : y ≠ a) : IsClosed ({y} : Set S) := by
  refine closure_subset_iff_isClosed.mp fun z hz => ?_
  by_contra hzy
  have hz' : y ⤳ z := specializes_iff_mem_closure.2 hz
  have hya : y < a := lt_of_spec_ne hy hne
  have hzy' : z < y := lt_of_spec_ne hz' (fun h => hzy (by simp [h]))
  have h1 := Order.coheight_add_one_le hya
  have h2 := Order.coheight_add_one_le hzy'
  have h3 : (3 : ℕ∞) ≤ coheight z := by
    rw [ha] at h1
    calc (3 : ℕ∞) = 1 + 1 + 1 := by norm_num
      _ ≤ coheight y + 1 := by gcongr
      _ ≤ coheight z := h2
  have h4 := AlgebraicGeometry.coheight_le_topologicalKrullDim z
  have h5 : ((3 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) :=
    (WithBot.coe_le_coe.2 h3).trans (h4.trans (by simpa using hdim))
  have : (3 : ℕ∞) ≤ 2 := WithBot.coe_le_coe.1 h5
  exact absurd this (by decide)

/-- Two codimension-one points, one specializing to the other, are equal. -/
theorem eq_of_spec_codimOne {a b : S} (ha : coheight a = 1) (hb : coheight b = 1) (h : a ⤳ b) :
    a = b := by
  by_contra hne
  have hlt : b < a := lt_of_spec_ne h (Ne.symm hne)
  have := Order.coheight_add_one_le hlt
  rw [ha, hb] at this
  exact absurd this (by decide)

/-- Every codimension-one point has a closed point in its closure. -/
theorem exists_closed_in_closure (hdim : topologicalKrullDim S ≤ 2) {a : S} (ha : coheight a = 1) :
    ∃ p ∈ closure ({a} : Set S), IsClosed ({p} : Set S) := by
  by_cases hcl : IsClosed ({a} : Set S)
  · exact ⟨a, subset_closure rfl, hcl⟩
  · have : ¬ closure ({a} : Set S) ⊆ {a} := fun h => hcl (closure_subset_iff_isClosed.1 h)
    obtain ⟨y, hy, hya⟩ := Set.not_subset.1 this
    exact ⟨y, hy, isClosed_of_spec_codimOne hdim ha (specializes_iff_mem_closure.2 hy) hya⟩

end Core

section Assemble

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] [NoetherianSpace S]
  (L : S.Modules) [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {W : Type u} [Finite W]

/-- The codimension-one points of `Z(σ)` are exactly the `c i`. -/
theorem codimOne_mem_zeroSet_iff {σ : Γ(L, ⊤)} {c : Option W → CodimOne S}
    (h : PencilShape L σ c) (a : CodimOne S) :
    a.1 ∈ zeroSetOf L σ ↔ a ∈ Set.range c := by
  obtain ⟨hinj, hz⟩ := h
  constructor
  · intro ha
    rw [hz] at ha
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
    exact ⟨i, Subtype.ext (eq_of_spec_codimOne (c i).2 a.2
      (specializes_iff_mem_closure.2 hi))⟩
  · rintro ⟨i, rfl⟩
    rw [hz]
    exact Set.mem_iUnion.2 ⟨i, subset_closure rfl⟩

theorem exists_bad_set (hdim : topologicalKrullDim S ≤ 2)
    (hz : ∀ a : CodimOne S, ∀ τ : Γ(L, ⊤), (closure ({a.1} : Set S) ∩ zeroSetOf L τ).Nonempty)
    (σ : Γ(L, ⊤)) (c₀ : Option W → CodimOne S) (h₀ : PencilShape L σ c₀) :
    ∃ Bad : Set S, Bad.Finite ∧ (∀ p ∈ Bad, IsClosed ({p} : Set S)) ∧
      ∀ τ : Γ(L, ⊤), Disjoint (zeroSetOf L τ) Bad →
        ∀ c : Option W → CodimOne S, PencilShape L σ c → BaseFacts L σ τ c := by
  classical
  obtain ⟨pt, hpt⟩ : ∃ pt : CodimOne S → S, ∀ a, pt a ∈ closure ({a.1} : Set S) ∧
      IsClosed ({pt a} : Set S) := by
    choose pt hpt using fun a : CodimOne S => exists_closed_in_closure hdim a.2
    exact ⟨pt, hpt⟩
  let Cset : Set (CodimOne S) := {a | a.1 ∈ zeroSetOf L σ}
  have hC : Cset.Finite := (Set.finite_range c₀).subset fun a ha =>
    (codimOne_mem_zeroSet_iff L h₀ a).1 ha
  have hpair : ∀ a ∈ Cset, ∀ b ∈ Cset, a ≠ b →
      (closure ({a.1} : Set S) ∩ closure ({b.1} : Set S)).Finite ∧
      ∀ y ∈ closure ({a.1} : Set S) ∩ closure ({b.1} : Set S), IsClosed ({y} : Set S) := by
    intro a _ b _ hab
    refine proper_closed_finite a.1 (fun y hy hne => isClosed_of_spec_codimOne hdim a.2 hy hne)
      (isClosed_closure.inter isClosed_closure) Set.inter_subset_left ?_
    intro hsub
    have : a.1 ∈ closure ({b.1} : Set S) := (hsub (subset_closure rfl)).2
    exact hab (Subtype.ext (eq_of_spec_codimOne b.2 a.2 (specializes_iff_mem_closure.2 this))).symm
  let Bad : Set S := pt '' Cset ∪ ⋃ a ∈ Cset, ⋃ b ∈ Cset, ⋃ (_ : a ≠ b),
    (closure ({a.1} : Set S) ∩ closure ({b.1} : Set S))
  refine ⟨Bad, ?_, ?_, ?_⟩
  · refine (hC.image pt).union ?_
    refine hC.biUnion fun a ha => hC.biUnion fun b hb => ?_
    by_cases hab : a = b
    · subst hab; simp
    · have hab' : a ≠ b := hab
      have : (⋃ (_ : a ≠ b), (closure ({a.1} : Set S) ∩ closure ({b.1} : Set S))) =
          closure ({a.1} : Set S) ∩ closure ({b.1} : Set S) := by
        ext x; simp [hab']
      rw [this]
      exact (hpair a ha b hb hab).1
  · intro p hp
    rcases hp with ⟨a, _, rfl⟩ | hp
    · exact (hpt a).2
    · simp only [Set.mem_iUnion] at hp
      obtain ⟨a, ha, b, hb, hab, hpab⟩ := hp
      exact (hpair a ha b hb hab).2 p hpab
  · intro τ hτ c hc
    have hCc : ∀ a : CodimOne S, a ∈ Cset ↔ a ∈ Set.range c :=
      fun a => codimOne_mem_zeroSet_iff L hc a
    have hcC : ∀ i, c i ∈ Cset := fun i => (hCc _).2 ⟨i, rfl⟩
    have hZ := hc.2
    have hptBad : ∀ i, pt (c i) ∈ Bad := fun i => Or.inl ⟨c i, hcC i, rfl⟩
    have hτclosed := Avoid.isClosed_zeroSetOf L τ
    have hcomp : ∀ i, (closure ({(c i).1} : Set S) ∩ zeroSetOf L τ).Finite ∧
        ∀ y ∈ closure ({(c i).1} : Set S) ∩ zeroSetOf L τ, IsClosed ({y} : Set S) := by
      intro i
      refine proper_closed_finite (c i).1
        (fun y hy hne => isClosed_of_spec_codimOne hdim (c i).2 hy hne)
        (isClosed_closure.inter hτclosed) Set.inter_subset_left ?_
      intro hsub
      have := (hsub (hpt (c i)).1).2
      exact Set.disjoint_left.1 hτ this (hptBad i)
    have hP : zeroSetOf L σ ∩ zeroSetOf L τ =
        ⋃ i, (closure ({(c i).1} : Set S) ∩ zeroSetOf L τ) := by
      rw [hZ, Set.iUnion_inter]
    have hPfin : (zeroSetOf L σ ∩ zeroSetOf L τ).Finite := by
      rw [hP]; exact Set.finite_iUnion fun i => (hcomp i).1
    have hPcl : ∀ y ∈ zeroSetOf L σ ∩ zeroSetOf L τ, IsClosed ({y} : Set S) := by
      intro y hy
      rw [hP] at hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy
      exact (hcomp i).2 y hi
    haveI : Finite ↥(zeroSetOf L σ ∩ zeroSetOf L τ) := hPfin.to_subtype
    obtain ⟨e⟩ : Nonempty (↥(zeroSetOf L σ ∩ zeroSetOf L τ) ≃
        Fin (Nat.card ↥(zeroSetOf L σ ∩ zeroSetOf L τ))) := ⟨Finite.equivFin _⟩
    refine ⟨Nat.card ↥(zeroSetOf L σ ∩ zeroSetOf L τ), fun q => (e.symm q).1, ?_, ?_, ?_, ?_⟩
    · intro q q' h
      exact e.symm.injective (Subtype.ext h)
    · intro q
      exact hPcl _ (e.symm q).2
    · ext y
      constructor
      · intro hy
        exact ⟨e ⟨y, hy⟩, by beta_reduce; rw [Equiv.symm_apply_apply]⟩
      · rintro ⟨q, rfl⟩
        exact (e.symm q).2
    · intro i
      obtain ⟨z, hz1, hz2⟩ := hz (c i) τ
      have hzP : z ∈ zeroSetOf L σ ∩ zeroSetOf L τ :=
        ⟨by rw [hZ]; exact Set.mem_iUnion.2 ⟨i, hz1⟩, hz2⟩
      refine ⟨e ⟨z, hzP⟩, by beta_reduce; rw [Equiv.symm_apply_apply]; exact hz1, ?_⟩
      intro i' hne hmem
      beta_reduce at hmem
      rw [Equiv.symm_apply_apply] at hmem
      have hne' : c i ≠ c i' := fun h => hne (hc.1 h).symm
      have hBad : z ∈ Bad := Or.inr (Set.mem_iUnion₂.2 ⟨c i, hcC i, Set.mem_iUnion₂.2
        ⟨c i', hcC i', Set.mem_iUnion.2 ⟨hne', ⟨hz1, hmem⟩⟩⟩⟩)
      exact Set.disjoint_left.1 hτ hz2 hBad

end Assemble


end KLOS.Lsim.Dense

end
