module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankIdeal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankCurve

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Geometric facts about the member `C_u` of a pencil (inputs of `fibre_relation`, `rankOneData_of_fibre`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense.Rk

section

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {K : Type u} [Field K]
  {gS : S ⟶ Spec (.of K)} {W : Type u}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {c : Option W → CodimOne S}

theorem range_memι (u : K) :
    Set.range (memι gS L s₀ s₁ u) = zeroSetOf L (KLOS.pencilSec L s₀ s₁ u gS) :=
  range_zeroScheme_subschemeι L _

theorem base_subset_range (P : PencilData gS L s₀ s₁ c) (u : K) (q : Fin P.r) :
    P.p q ∈ Set.range (memι gS L s₀ s₁ u) := by
  rw [range_memι]
  refine zeroSetOf_pencil_base gS L s₀ s₁ u ?_
  rw [P.base_eq]; exact ⟨q, rfl⟩

theorem inter_subset (P : PencilData gS L s₀ s₁ c) (u : K) (hu : u ≠ 0) (i : Option W) :
    closure {(c i).1} ∩ Set.range (memι gS L s₀ s₁ u) ⊆ Set.range P.p := by
  rintro x ⟨hx1, hx2⟩
  rw [range_memι] at hx2
  have hx0 : x ∈ zeroSetOf L s₀ := by
    rw [P.zero_eq]; exact Set.mem_iUnion.2 ⟨i, hx1⟩
  rw [← P.base_eq, ← zeroSetOf_pencil_inter gS L s₀ s₁ u 0 hu]
  refine ⟨hx2, ?_⟩
  rw [show KLOS.pencilSec L s₀ s₁ 0 gS = s₀ from pencilSec_zero gS L s₀ s₁]
  exact hx0

/-- `C_u` is not contained in a curve `closure {x}` lying in another member `Z(s_{u'})`, `u' ≠ u`. -/
theorem not_range_subset (P : PencilData gS L s₀ s₁ c) (u : K) (hu : u ∈ P.G) (u' : K) (hne : u ≠ u')
    (x : S) (hx : closure {x} ⊆ zeroSetOf L (KLOS.pencilSec L s₀ s₁ u' gS)) :
    ¬ Set.range (memι gS L s₀ s₁ u) ⊆ closure {x} := by
  intro hsub
  haveI := (P.hG u hu).1
  haveI := (P.hG u hu).2.1
  haveI := (P.hG u hu).2.2.1
  have hrange : Set.range (memι gS L s₀ s₁ u) ⊆ Set.range P.p := by
    rw [← P.base_eq, ← zeroSetOf_pencil_inter gS L s₀ s₁ u u' hne, ← range_memι]
    exact fun z hz => ⟨hz, hx (hsub hz)⟩
  set C := KLOS.pencilMember L s₀ s₁ u gS
  have hemb : Topology.IsClosedEmbedding (memι gS L s₀ s₁ u) :=
    (memι gS L s₀ s₁ u).isClosedEmbedding
  obtain ⟨q, hq⟩ := hrange ⟨genericPoint C, rfl⟩
  have hcl : IsClosed ({genericPoint C} : Set C) :=
    hemb.isClosed_iff_image_isClosed.2 (by rw [Set.image_singleton, ← hq]; exact P.p_closed q)
  exact not_isClosed_genericPoint (memι gS L s₀ s₁ u ≫ gS) hcl

end

theorem genericPoint_notMem_closure_codimOne {S : Scheme.{u}} [IrreducibleSpace S] (x : CodimOne S) :
    genericPoint S ∉ closure {x.1} := by
  intro h
  have hx : x.1 = genericPoint S :=
    Stacks.EtaleCohomology.eq_genericPoint_of_specializes S (specializes_iff_mem_closure.2 h)
  have h1 := x.2
  rw [hx] at h1
  have hmax : IsMax (genericPoint S) := fun z _ =>
    Scheme.le_iff_specializes.2 (genericPoint_specializes z)
  rw [Order.coheight_eq_zero.2 hmax] at h1
  exact absurd h1 (by norm_num)

end KLOS.Lsim.Dense.Rk

end
