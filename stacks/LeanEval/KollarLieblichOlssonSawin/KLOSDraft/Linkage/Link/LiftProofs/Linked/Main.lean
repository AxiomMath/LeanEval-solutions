module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Linked.ImageDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Linked.Topology
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.GlueProofs.Pow
public import StacksFrontier.AlgebraicGeometry.LiftInvertible.ClosedUnion
public import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing

set_option maxSynthPendingDepth 3

/-!
# `exists_linked_of_section` assembled from the leaves (H6)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift

open KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

theorem range_unionι {Z W : Set X} (hZ : IsClosed Z) (hW : IsClosed W) :
    Set.range (unionι Z W) = Z ∪ W := by
  show Set.range (unionIdeal Z W).subschemeι = _
  refine (Scheme.IdealSheafData.range_subschemeι _).trans ?_
  unfold unionIdeal
  rw [Stacks.IdealSheafData.support_inf]
  have h1 : ((redIdeal Z).support : Set X) = Z := by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact range_redSubι hZ
  have h2 : ((redIdeal W).support : Set X) = W := by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact range_redSubι hW
  rw [TopologicalSpace.Closeds.coe_sup, h1, h2]

theorem genericPoint_mem_iff [IsIntegral X] {Z : Set X} (hZ : IsClosed Z) :
    genericPoint X ∈ Z ↔ Z = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec X).def]
    exact closure_minimal (by simpa using h) hZ
  · rintro rfl; trivial

theorem nonempty_inter_of_dim_zero {Z W : Set X}
    (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ)) : (Z ∩ W).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hE : IsEmpty ↥(Z ∩ W) := by rw [hne]; infer_instance
  have hE' : IsEmpty (TopologicalSpace.IrreducibleCloseds ↥(Z ∩ W)) :=
    ⟨fun S => by
      obtain ⟨x, -⟩ := S.isIrreducible.nonempty
      exact hE.false x⟩
  have : topologicalKrullDim ↥(Z ∩ W) = ⊥ := Order.krullDim_eq_bot
  rw [hdim] at this
  exact absurd this (by simp)

/-- **H6 assembled.** -/
theorem exists_linked_of_section' [IsIntegral X] [IsLocallyNoetherian X] {n r : ℕ}
    (h : Hr X k f n r) (L : X.Modules)
    [IsInvertibleModule X L] (hL : IsAmple X L) (Z W : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z)
    (hW : IsClosed W ∧ IsIrreducible W) (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ))
    (HZ HW : CodimOne X) (hHZ : InQL L HZ) (hHW : InQL L HW) (hdZ : Disjoint (PD HZ) (Z ∩ W))
    (hdW : Disjoint (PD HW) (Z ∩ W)) {m : ℕ} (hm : 0 < m) (t : Γ(tensorPowModule X L m, ⊤))
    (htZ : (Stacks.Ample.nonvanishingLocus _ t)ᶜ ∩ Z = PD HZ ∩ Z)
    (htW : (Stacks.Ample.nonvanishingLocus _ t)ᶜ ∩ W = PD HW ∩ W) :
    ∃ H : CodimOne X, InQL L H ∧ PD H ∩ Z = PD HZ ∩ Z ∧ PD H ∩ W = PD HW ∩ W := by
  obtain ⟨p, hpZ, hpW⟩ := nonempty_inter_of_dim_zero hdim
  by_cases hZu : Z = Set.univ
  · subst hZu
    refine ⟨HZ, hHZ, rfl, ?_⟩
    simp only [Set.inter_univ] at htZ
    rw [← htZ]; exact htW
  by_cases hWu : W = Set.univ
  · subst hWu
    refine ⟨HW, hHW, ?_, rfl⟩
    simp only [Set.inter_univ] at htW
    rw [← htW]; exact htZ
  -- the main case: `Z ≠ X ≠ W`
  haveI := h.np.isProper
  haveI := h.np.charZero
  haveI : Infinite k := inferInstance
  have hηZ : genericPoint X ∉ Z := fun hh => hZu ((genericPoint_mem_iff hZ.1).1 hh)
  have hηW : genericPoint X ∉ W := fun hh => hWu ((genericPoint_mem_iff hW.1).1 hh)
  have hrange := range_unionι hZ.1 hW.1
  have hηU : genericPoint X ∉ Set.range (unionι Z W) := by
    rw [hrange]; rintro (hh | hh)
    exacts [hηZ hh, hηW hh]
  have hn2 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    have h1 : 1 ≤ r := by rcases h.adm with rfl | ⟨rfl, _⟩ <;> omega
    rw [h.dim]
    have : 2 ≤ n := by have := h.lt; omega
    exact_mod_cast this
  obtain ⟨m₀, hm₀⟩ := serre_generated h.np L hL (unionι Z W)
  obtain ⟨n₀, hn₀⟩ := exists_imageDimGE_ker h.np hn2 L hL (unionι Z W) hηU
  set b := m₀ + n₀ + 1 with hb
  have hbpos : 0 < b := Nat.succ_pos _
  obtain ⟨Pg, P, hnv, -, -, -⟩ := exists_secPow L hbpos m
  have hmb : m * b ≥ m₀ ∧ m * b ≥ n₀ := by constructor <;> nlinarith
  haveI : IsInvertibleModule X (tensorPowModule X L ((m * b : ℕ) : ℤ)) := inferInstance
  let M : X.Modules := tensorPowModule X L ((m * b : ℕ) : ℤ)
  let a₀ : Stacks.Bertini.globalSections k f M := Pg t
  let V : LinSys f M := LinearMap.ker (resLin (f := f) (unionι Z W) M)
  have hnvt : ∀ y : CodimOne X, y.1 ∈ Z ∪ W →
      y.1 ∈ Stacks.Ample.nonvanishingLocus M (secA a₀) := by
    intro y hy
    have e1 : Stacks.Ample.nonvanishingLocus M (secA a₀) = Stacks.Ample.nonvanishingLocus _ t := hnv t
    rw [e1]
    by_contra hy'
    rcases hy with hyZ | hyW
    · have h1 : y.1 ∈ (Stacks.Ample.nonvanishingLocus _ t)ᶜ ∩ Z := ⟨hy', hyZ⟩
      rw [htZ] at h1
      have h2 := closure_eq_of_mem_codimOne hZ.1 hZ.2 hZu y hyZ
      have h3 : Z ⊆ PD HZ := by
        rw [← h2]; exact closure_minimal (by simpa using h1.1) isClosed_closure
      exact Set.disjoint_left.1 hdZ (h3 hpZ) ⟨hpZ, hpW⟩
    · have h1 : y.1 ∈ (Stacks.Ample.nonvanishingLocus _ t)ᶜ ∩ W := ⟨hy', hyW⟩
      rw [htW] at h1
      have h2 := closure_eq_of_mem_codimOne hW.1 hW.2 hWu y hyW
      have h3 : W ⊆ PD HW := by
        rw [← h2]; exact closure_minimal (by simpa using h1.1) isClosed_closure
      exact Set.disjoint_left.1 hdW (h3 hpW) ⟨hpZ, hpW⟩
  have hmob : IsMobile (V ⊔ Submodule.span k {a₀}) := by
    intro y
    by_cases hy : y.1 ∈ Set.range (unionι Z W)
    · refine ⟨a₀, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), ?_⟩
      rw [← compl_nonvanishingLocus_eq M]
      exact fun hc => hc (hnvt y (hrange ▸ hy))
    · obtain ⟨s, hs0, hsy⟩ := hm₀ (m * b) hmb.1 y.1 hy
      refine ⟨(s : Stacks.Bertini.globalSections k f M), Submodule.mem_sup_left hs0, ?_⟩
      rw [← compl_nonvanishingLocus_eq M]
      exact fun hc => hc hsy
  have himg : ImageDimGE 2 (V ⊔ Submodule.span k {a₀}) :=
    KLOS.Link.Lift.ImageDimGE.mono (hn₀ (m * b) hmb.2) le_sup_left
  obtain ⟨w, hwV, hirr⟩ := exists_irreducible_member (f := f) M (unionι Z W) a₀ hmob himg
  let s : Γ(M, ⊤) := secA (a₀ + w)
  have key : ∀ (T : Set X) (hT : IsClosed T) (jT : redSub T ⟶ unionSub Z W)
      (e : jT ≫ unionι Z W = redSubι T),
      (Stacks.Ample.nonvanishingLocus M s)ᶜ ∩ T = (Stacks.Ample.nonvanishingLocus _ t)ᶜ ∩ T := by
    intro T hT jT e
    have hw0 : pullbackGlobalSections (unionι Z W) M (secA w) = 0 := hwV
    have hw1 : pullbackGlobalSections (jT ≫ unionι Z W) M (secA w) = 0 :=
      Stacks.Divisors.pullbackGlobalSections_comp_eq_zero jT (unionι Z W) M _ hw0
    rw [e] at hw1
    have hs1 : pullbackGlobalSections (redSubι T) M s = pullbackGlobalSections (redSubι T) M (Pg t) := by
      show pullbackGlobalSections (redSubι T) M (secA (a₀ + w)) = _
      have : secA (a₀ + w) = Pg t + secA w := rfl
      rw [this, map_add, hw1, add_zero]
    have h1 := zeroAlong_pullbackGlobalSections (redSubι T) L (m * b) s
    have h2 := zeroAlong_pullbackGlobalSections (redSubι T) L (m * b) (Pg t)
    rw [hs1] at h1
    rw [h1] at h2
    rw [range_redSubι hT, hnv t] at h2
    rw [Set.inter_comm, h2, Set.inter_comm]
  have hZkey := key Z hZ.1 (unionJZ Z W) (unionJZ_ι Z W)
  have hWkey := key W hW.1 (unionJW Z W) (unionJW_ι Z W)
  rw [htZ] at hZkey
  rw [htW] at hWkey
  have hs0 : s ≠ 0 := by
    intro h0
    have : (Stacks.Ample.nonvanishingLocus M s) = ∅ := by rw [h0]; simp
    rw [this, Set.compl_empty, Set.univ_inter] at hZkey
    exact Set.disjoint_left.1 hdZ ((hZkey ▸ hpZ : p ∈ PD HZ ∩ Z).1) ⟨hpZ, hpW⟩
  obtain ⟨H, hH⟩ := exists_codimOne_of_irreducible M s hs0 (by
    rw [compl_nonvanishingLocus_eq M]; exact hirr)
  refine ⟨H, ⟨m * b, Nat.mul_pos hm hbpos, s, hH⟩, ?_, ?_⟩
  · rw [← hH]; exact hZkey
  · rw [← hH]; exact hWkey

end KLOS.Link.Lift

end
