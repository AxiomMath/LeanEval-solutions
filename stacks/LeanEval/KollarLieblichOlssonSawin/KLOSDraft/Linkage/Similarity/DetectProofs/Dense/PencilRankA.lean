module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankDecomp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankGeo
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.Restrict

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The fibre relation `μ i_y(B, C_u) = Σ e_i i_y(D_i, C_u)` at the base points

Assembly of `fibre_relation` (`PencilRank.lean`) from the divisor decomposition on the regular
locus `V` (`PencilRankDecomp.lean`), the equality `Z(s_{u₁})|_{C_u} = Z(s₀)|_{C_u}`
(`PencilRankIdeal.lean`) and the length formula of `length_comap_prod`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense.Rk

section

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] {K : Type u} [Field K]
  {gS : S ⟶ Spec (.of K)} {W : Type u}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {c : Option W → CodimOne S}

/-- The zero set of the pullback of a section is the preimage of the zero set. -/
theorem zeroSetOf_pbs {X' X : Scheme.{u}} (j : X' ⟶ X) (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (s : Γ(M, ⊤)) :
    zeroSetOf ((Scheme.Modules.pullback j).obj M)
        (ConcreteCategory.hom (pullbackGlobalSections j M) s) = j ⁻¹' zeroSetOf M s := by
  have h := Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection j M s
  rw [h]
  exact zeroSetOf_resSec j M s

theorem supportSet_top_eq (X : Scheme.{u}) : (⊤ : X.IdealSheafData).supportSet = ∅ := by
  ext x
  rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
  simp only [Scheme.IdealSheafData.support_top, Set.mem_empty_iff_false, iff_false]
  intro h
  exact h

theorem fibre_aux [Fintype W] [CompactSpace S] (P : PencilData gS L s₀ s₁ c) (u : K) (hu : u ∈ P.G)
    (hne : u ≠ P.u₁) :
    haveI := (P.hG u hu).1
    haveI := (P.hG u hu).2.1
    ∃ (μ : ℕ) (e : Option W → ℕ), 0 < μ ∧ ∀ y : KLOS.pencilMember L s₀ s₁ u gS,
      memι gS L s₀ s₁ u y ∈ Set.range P.p →
        μ * (intersMult (memι gS L s₀ s₁ u) y P.b.1).toNat =
          ∑ i, e i * (intersMult (memι gS L s₀ s₁ u) y (c i).1).toNat := by
  haveI := (P.hG u hu).1
  haveI := (P.hG u hu).2.1
  haveI := (P.hG u hu).2.2.1
  have hu0 : u ≠ 0 := fun h => P.zero_notMem (h ▸ hu)
  have hCV := (P.hG u hu).2.2.2
  set ι := memι gS L s₀ s₁ u with hι
  set V := P.V with hVdef
  haveI hYint : IsIntegral V.toScheme := KLOS.Lsim.isIntegral_V V P.hV
  haveI : CompactSpace V.toScheme := by
    haveI : IsNoetherian S := ⟨⟩
    haveI : TopologicalSpace.NoetherianSpace S := inferInstance
    exact isCompact_iff_compactSpace.1 (TopologicalSpace.NoetherianSpace.isCompact (V : Set S))
  haveI : IsNoetherian V.toScheme := ⟨⟩
  have hY := KLOS.Lsim.ufd_stalk V P.hV
  set g := liftV V ι hCV with hg
  have hfac : g ≫ V.ι = ι := IsOpenImmersion.lift_fac _ _ _
  haveI : IsClosedImmersion (g ≫ V.ι) := by rw [hfac]; infer_instance
  haveI : IsClosedImmersion g := IsClosedImmersion.of_comp g V.ι
  set M := (Scheme.Modules.pullback V.ι).obj L with hM
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible V.toScheme.sheaf.obj
    V.toScheme.ringCatSheaf.property M := inferInstance
  set e := KLOS.Lsim.codimOneEquivV V P.hV with he_def
  have hgen : ∀ b : CodimOne S, V.ι (e b).genericPoint = b.1 :=
    KLOS.Lsim.ι_genericPoint_codimOneEquivV V P.hV
  have hcl : ∀ b : CodimOne S, closure {(e b).genericPoint} = V.ι ⁻¹' closure {b.1} := by
    intro b
    rw [V.ι.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton,
      hgen]
  let t : K → Γ(M, ⊤) := fun w =>
    ConcreteCategory.hom (pullbackGlobalSections V.ι L) (KLOS.pencilSec L s₀ s₁ w gS)
  have hzs : ∀ w, zeroSetOf M (t w) = V.ι ⁻¹' zeroSetOf L (KLOS.pencilSec L s₀ s₁ w gS) :=
    fun w => zeroSetOf_pbs V.ι L _
  have hZ : ∀ w, Stacks.Divisors.zeroScheme V.toScheme M (t w) =
      (Stacks.Chow.zeroSchemeOfSection S L (KLOS.pencilSec L s₀ s₁ w gS)).comap V.ι :=
    fun w => Stacks.Divisors.zeroScheme_pullback V.ι L _
  -- a base point lies in `V`
  obtain ⟨q0, -⟩ := P.private_pt none
  have hq0V : P.p q0 ∈ (V : Set S) := hCV (Rk.base_subset_range P u q0)
  have hηV : genericPoint S ∈ V :=
    ((genericPoint_spec S).mem_open_set_iff V.isOpen).2 ⟨_, trivial, hq0V⟩
  -- `t 0 ≠ 0`
  have ht0 : t 0 ≠ 0 := by
    intro h0
    have h1 : zeroSetOf M (t 0) = Set.univ := by
      rw [h0]; simp [zeroSetOf]
    have h2 : (⟨genericPoint S, hηV⟩ : V.toScheme) ∈ zeroSetOf M (t 0) := by rw [h1]; trivial
    rw [hzs 0] at h2
    have h3 : genericPoint S ∈ zeroSetOf L (KLOS.pencilSec L s₀ s₁ 0 gS) := h2
    rw [pencilSec_zero, P.zero_eq] at h3
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h3
    exact genericPoint_notMem_closure_codimOne (c i) hi
  have ht1 : t P.u₁ ≠ 0 := by
    intro h0
    have h1 : zeroSetOf M (t P.u₁) = Set.univ := by
      rw [h0]; simp [zeroSetOf]
    have h2 : (⟨genericPoint S, hηV⟩ : V.toScheme) ∈ zeroSetOf M (t P.u₁) := by rw [h1]; trivial
    rw [hzs] at h2
    have h3 : genericPoint S ∈ zeroSetOf L (KLOS.pencilSec L s₀ s₁ P.u₁ gS) := h2
    rw [← P.b_eq] at h3
    exact genericPoint_notMem_closure_codimOne P.b h3
  -- decomposition on `V`
  obtain ⟨a, ha⟩ := zeroScheme_eq_prod hY (fun i => e (c i)) M (t 0) ht0 (by
    intro x hx
    rw [hzs 0, Set.mem_preimage, pencilSec_zero, P.zero_eq] at hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨i, by rw [hcl]; exact hi⟩)
  obtain ⟨μ, hμ⟩ := zeroScheme_eq_pow hY (e P.b) M (t P.u₁) ht1 (by
    intro x hx
    rw [hzs, Set.mem_preimage, ← P.b_eq] at hx
    rw [hcl]; exact hx)
  have hμpos : 0 < μ := by
    rcases Nat.eq_zero_or_pos μ with h0 | h0
    · exfalso
      subst h0
      have hb0 : P.p q0 ∈ zeroSetOf L s₀ ∩ zeroSetOf L s₁ := by rw [P.base_eq]; exact ⟨q0, rfl⟩
      have hq1 : P.p q0 ∈ zeroSetOf L (KLOS.pencilSec L s₀ s₁ P.u₁ gS) :=
        zeroSetOf_pencil_base gS L s₀ s₁ P.u₁ hb0
      have hz : (⟨P.p q0, hq0V⟩ : V.toScheme) ∈ zeroSetOf M (t P.u₁) := by
        rw [hzs]; exact hq1
      have h := KLOS.Lsim.zeroSetOf_eq_supportSet' M (t P.u₁)
      rw [Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme, hμ, pow_zero] at h
      rw [h] at hz
      simp at hz
      have hz' : (⟨P.p q0, hq0V⟩ : V.toScheme) ∈ (⊤ : V.toScheme.IdealSheafData).supportSet := hz
      rw [supportSet_top_eq] at hz'
      exact hz'
    · exact h0
  have hJ0 : (a.prod fun i n => (e (c i)).idealSheaf ^ n).comap g =
      (Stacks.Chow.zeroSchemeOfSection S L s₀).comap ι := by
    rw [← ha, hZ 0, pencilSec_zero, ← Scheme.IdealSheafData.comap_comp, hfac]
  have hJ1 : ((e P.b).idealSheaf ^ μ).comap g =
      (Stacks.Chow.zeroSchemeOfSection S L (KLOS.pencilSec L s₀ s₁ P.u₁ gS)).comap ι := by
    rw [← hμ, hZ, ← Scheme.IdealSheafData.comap_comp, hfac]
  have hEq : ((e P.b).idealSheaf ^ μ).comap g = (a.prod fun i n => (e (c i)).idealSheaf ^ n).comap g := by
    rw [hJ1, hJ0]
    exact comap_zeroScheme_pencil_eq gS L s₀ s₁ u P.u₁ hu0 (Ne.symm hne)
  have hnot_c : ∀ i, ¬ Set.range ι ⊆ closure {(c i).1} := fun i =>
    not_range_subset P u hu 0 hu0 _ (by
      rw [pencilSec_zero, P.zero_eq]
      exact Set.subset_iUnion (fun i => closure {(c i).1}) i)
  have hnot_b : ¬ Set.range ι ⊆ closure {P.b.1} :=
    not_range_subset P u hu P.u₁ hne _ P.b_eq.le
  have hD : ∀ i, g (genericPoint (KLOS.pencilMember L s₀ s₁ u gS)) ∉
      closure {((fun i => e (c i)) i).genericPoint} := fun i =>
    genericPoint_not_mem_closure_of_comp V.ι g ι hfac _ (by rw [hgen]; exact hnot_c i)
  have hDb : ∀ _ : Unit, g (genericPoint (KLOS.pencilMember L s₀ s₁ u gS)) ∉
      closure {((fun _ : Unit => e P.b) ()).genericPoint} := fun _ =>
    genericPoint_not_mem_closure_of_comp V.ι g ι hfac _ (by rw [hgen]; exact hnot_b)
  refine ⟨μ, fun i => a i, hμpos, fun y hy => ?_⟩
  obtain ⟨q, hq⟩ := hy
  have hclosed : IsClosed ({y} : Set (KLOS.pencilMember L s₀ s₁ u gS)) :=
    (memι gS L s₀ s₁ u).isClosedEmbedding.isClosed_iff_image_isClosed.2 (by
      rw [Set.image_singleton, ← hq]; exact P.p_closed q)
  have hyc := coheight_eq_one_of_isClosed (memι gS L s₀ s₁ u ≫ gS) y hclosed
  have hlen1 := length_comap_prod hY g (fun i => e (c i)) a hD y hyc
  have hlen2 := length_comap_prod hY g (fun _ : Unit => e P.b) (Finsupp.single () μ) hDb y hyc
  rw [Finsupp.prod_single_index (by simp), hEq] at hlen2
  rw [hlen1] at hlen2
  have hI : ∀ b : CodimOne S, intersMult g y (e b).genericPoint = intersMult ι y b.1 := by
    intro b
    have := KLOS.Lsim.intersMult_comp_openImmersion V.ι g y (e b).genericPoint
    rw [hfac, hgen] at this
    exact this.symm
  simp only [hI] at hlen2
  rw [Finsupp.support_single_ne_zero () hμpos.ne', Finset.sum_singleton, Finsupp.single_eq_same]
    at hlen2
  rw [← hlen2]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [Finsupp.notMem_support_iff.1 hi, zero_mul]

end

end KLOS.Lsim.Dense.Rk

end
