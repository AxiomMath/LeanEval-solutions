module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.TPencilProof
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.UncountableAssembly

set_option maxSynthPendingDepth 3

/-!
# Algebraicity criterion I (book P-6.3.3): assembly from the Fibres nodes
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pcore

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem vertical_of_singleton_mem (F : PencilField f) {y : CodimOne X}
    (h : {y} ∈ pTPencil f F) : pVertical f F y ∧ memberOf f F y = {y} := by
  obtain ⟨y1, hy1, hy⟩ := (mem_pTPencil_iff F _).mp h
  have hmem : y ∈ memberOf f F y1 := by rw [← hy]; rfl
  refine ⟨hmem.1, ?_⟩
  have := memberOf_eq_of_pRing_eq_of_cc F (y := y1) (y' := y) hmem.2.1.symm hmem.2.2.symm
  rw [← this, ← hy]

theorem tSupp_memberOf_eq_pFibre (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) {z : CodimOne X} (hz : pVertical f F z)
    (hsz : (pComponents f F z).Subsingleton) : tSupp (memberOf f F z) = pFibre f F z := by
  have hcomp : pComponents f F z = {z} := Set.Subsingleton.eq_singleton_of_mem hsz ⟨hz, rfl⟩
  rw [memberOf_eq_singleton F hz hsz, pFibre_eq_iUnion hX F hF hz, hcomp]
  simp [tSupp]

theorem pComponents_eq_singleton (F : PencilField f) {z : CodimOne X} (hz : pVertical f F z)
    (hsz : (pComponents f F z).Subsingleton) : pComponents f F z = {z} :=
  Set.Subsingleton.eq_singleton_of_mem hsz ⟨hz, rfl⟩

/-- Two good singleton members over distinct places. -/
theorem pRing_ne_of_good (F : PencilField f) {y y' : CodimOne X} (hy : pVertical f F y)
    (hsy : (pComponents f F y).Subsingleton) (hne : y ≠ y') (hy' : pVertical f F y') :
    pRing f F y.1 ≠ pRing f F y'.1 := by
  intro hr
  exact hne (hsy ⟨hy, rfl⟩ ⟨hy', hr.symm⟩)

/-- The good singleton members shared by `𝒟` and `|D|_t`. -/
def GoodSet (f : X ⟶ Spec (.of k)) (G : PencilField f) (𝒟 : Set (Set (CodimOne X))) :
    Set (CodimOne X) :=
  {y | {y} ∈ 𝒟 ∧ {y} ∈ pTPencil f G ∧ pVertical f G y ∧ (pComponents f G y).Subsingleton}

theorem goodSet_infinite (hX : NPVar X k f) [IsProper f] (G : PencilField f) (hG : G.IsPencil f)
    (hc : G.IsRelClosed f) {𝒟 : Set (Set (CodimOne X))}
    (hinf : {y : CodimOne X | {y} ∈ 𝒟 ∧ {y} ∈ pTPencil f G}.Infinite) :
    (GoodSet f G 𝒟).Infinite := by
  have hbad := finite_reducible hX G hG hc
  refine (hinf.diff hbad).mono ?_
  rintro y ⟨⟨h1, h2⟩, h3⟩
  have hv := (vertical_of_singleton_mem G h2).1
  exact ⟨h1, h2, hv, by by_contra h; exact h3 ⟨hv, h⟩⟩

theorem base_eq (hX : NPVar X k f) [IsProper f] (G : PencilField f) (hG : G.IsPencil f)
    {𝒟 : Set (Set (CodimOne X))} {B𝒟 : Set X} (h𝒟 : IsTPencilWith 𝒟 B𝒟)
    (hgood : (GoodSet f G 𝒟).Infinite) : B𝒟 = pBase f G := by
  obtain ⟨Fin, hFin, hFe⟩ := h𝒟.inter_eq
  have hFinPre : {y : CodimOne X | {y} ∈ Fin}.Finite :=
    hFin.preimage (Set.singleton_injective.injOn)
  obtain ⟨y, ⟨⟨h1, h2, h3, h4⟩, hyF⟩, y', ⟨⟨h1', h2', h3', h4'⟩, hyF'⟩, hne⟩ :=
    (hgood.diff hFinPre).nontrivial
  have hE := hFe {y} h1 {y'} h1' hyF hyF' (fun h => hne (Set.singleton_injective h))
  have hs1 : tSupp ({y} : Set (CodimOne X)) = pFibre f G y := by
    rw [← (vertical_of_singleton_mem G h2).2]
    exact tSupp_memberOf_eq_pFibre hX G hG h3 h4
  have hs2 : tSupp ({y'} : Set (CodimOne X)) = pFibre f G y' := by
    rw [← (vertical_of_singleton_mem G h2').2]
    exact tSupp_memberOf_eq_pFibre hX G hG h3' h4'
  rw [hs1, hs2] at hE
  rw [← hE]
  exact pFibre_inter_eq_pBase hX G hG h3 h3' (pRing_ne_of_good G h3 h4 hne h3')

theorem tSupp_singleton_good (hX : NPVar X k f) [IsProper f] (G : PencilField f)
    (hG : G.IsPencil f) {𝒟 : Set (Set (CodimOne X))} {s : CodimOne X} (hs : s ∈ GoodSet f G 𝒟) :
    tSupp ({s} : Set (CodimOne X)) = pFibre f G s := by
  obtain ⟨-, h2, h3, h4⟩ := hs
  rw [← (vertical_of_singleton_mem G h2).2]
  exact tSupp_memberOf_eq_pFibre hX G hG h3 h4

theorem vertical_of_mem (hX : NPVar X k f) [IsProper f] (G : PencilField f) (hG : G.IsPencil f)
    {𝒟 : Set (Set (CodimOne X))} (h𝒟 : IsTPencilWith 𝒟 (pBase f G))
    (hgood : (GoodSet f G 𝒟).Infinite) {D : Set (CodimOne X)} (hD : D ∈ 𝒟) {y : CodimOne X}
    (hy : y ∈ D) : pVertical f G y := by
  by_contra hnv
  have hinj : (GoodSet f G 𝒟).InjOn fun s => pRing f G s.1 := by
    intro s hs s' hs' hr
    by_contra hne
    exact pRing_ne_of_good G hs.2.2.1 hs.2.2.2 hne hs'.2.2.1 hr
  have hdense := horizontal_dense hX G hG hnv hgood (fun s hs => hs.2.2.1) hinj
  have hsub : (⋃ s ∈ GoodSet f G 𝒟, closure {y.1} ∩ pFibre f G s) ⊆ pBase f G := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨s, hs, hzy, hzs⟩ := hz
    have hne : D ≠ {s} := by
      intro h
      apply hnv
      have : y = s := by rw [h] at hy; exact hy
      rw [this]; exact hs.2.2.1
    have hyD : closure {y.1} ⊆ tSupp D :=
      closure_minimal (by
        intro w hw
        rw [Set.mem_singleton_iff.mp hw]
        simp only [tSupp, Set.mem_iUnion]
        exact ⟨y, hy, subset_closure rfl⟩) (by
        have := (h𝒟.finite_nonempty D hD).1
        exact Pcore.isClosed_tSupp this)
    refine h𝒟.inter_subset D hD {s} hs.1 hne ⟨hyD hzy, ?_⟩
    rw [tSupp_singleton_good hX G hG hs]
    exact hzs
  have hcl : IsClosed (pBase f G) := (isCodimTwo_pBase hX G hG).1
  exact coheight_not_mem_pBase hX G hG y (hcl.closure_subset_iff.mpr hsub hdense)

theorem isClosed_pFibre (hX : NPVar X k f) [IsProper f] (G : PencilField f) (hG : G.IsPencil f)
    {y : CodimOne X} (hy : pVertical f G y) : IsClosed (pFibre f G y) := by
  rw [pFibre_eq_iUnion hX G hG hy]
  exact (finite_pComponents hX G hG hy).isClosed_biUnion fun _ _ => isClosed_closure

theorem exists_memberOf_supset (hX : NPVar X k f) [IsProper f] (G : PencilField f)
    (hG : G.IsPencil f) {𝒟 : Set (Set (CodimOne X))} (h𝒟 : IsTPencilWith 𝒟 (pBase f G))
    (hgood : (GoodSet f G 𝒟).Infinite) {D : Set (CodimOne X)} (hD : D ∈ 𝒟) :
    ∃ y0 : CodimOne X, pVertical f G y0 ∧ y0 ∈ D ∧ D ⊆ memberOf f G y0 := by
  obtain ⟨hDfin, y0, hy0⟩ := h𝒟.finite_nonempty D hD
  have hv : ∀ y ∈ D, pVertical f G y := fun y hy => vertical_of_mem hX G hG h𝒟 hgood hD hy
  have hconn := h𝒟.connected D hD
  set T := tSupp D \ pBase f G with hT
  have hyT : ∀ y ∈ D, y.1 ∈ T := fun y hy =>
    ⟨by simp only [tSupp, Set.mem_iUnion]; exact ⟨y, hy, subset_closure rfl⟩,
      coheight_not_mem_pBase hX G hG y⟩
  have hTfib : ∀ z ∈ T, ∃ y ∈ D, z ∈ pFibre f G y := by
    intro z hz
    have := hz.1
    simp only [tSupp, Set.mem_iUnion] at this
    obtain ⟨y, hy, hzy⟩ := this
    exact ⟨y, hy, closure_subset_pFibre hX G hG (hv y hy) hzy⟩
  -- all members of `D` lie over the same place
  have hring : ∀ y ∈ D, pRing f G y.1 = pRing f G y0.1 := by
    intro y1 hy1
    by_contra hne
    let t := pFibre f G y0
    let t' := ⋃ y ∈ {y ∈ D | pRing f G y.1 ≠ pRing f G y0.1}, pFibre f G y
    have ht : IsClosed t := isClosed_pFibre hX G hG (hv y0 hy0)
    have ht' : IsClosed t' :=
      (hDfin.subset (fun y hy => hy.1)).isClosed_biUnion fun y hy =>
        isClosed_pFibre hX G hG (hv y hy.1)
    have hcover : T ⊆ t ∪ t' := by
      intro z hz
      obtain ⟨y, hy, hzy⟩ := hTfib z hz
      by_cases hr : pRing f G y.1 = pRing f G y0.1
      · left
        show z ∈ pFibre f G y0
        rw [← pFibre_eq_of_pRing_eq G hr]
        exact hzy
      · right
        exact Set.mem_biUnion (show y ∈ {y ∈ D | pRing f G y.1 ≠ pRing f G y0.1} from ⟨hy, hr⟩) hzy
    have h1 : (T ∩ t).Nonempty := ⟨y0.1, hyT y0 hy0, pFibre_self G (hv y0 hy0)⟩
    have h2 : (T ∩ t').Nonempty :=
      ⟨y1.1, hyT y1 hy1, Set.mem_biUnion (show y1 ∈ {y ∈ D | pRing f G y.1 ≠ pRing f G y0.1}
        from ⟨hy1, hne⟩) (pFibre_self G (hv y1 hy1))⟩
    obtain ⟨z, hzT, hzt, hzt'⟩ := isPreconnected_closed_iff.mp hconn.isPreconnected t t' ht ht'
      hcover h1 h2
    simp only [t', Set.mem_iUnion] at hzt'
    obtain ⟨y2, hy2, hzy2⟩ := hzt'
    have := pFibre_inter_eq_pBase hX G hG (hv y0 hy0) (hv y2 hy2.1) (fun h => hy2.2 h.symm)
    exact hzT.2 (this ▸ ⟨hzt, hzy2⟩)
  -- `T` lies in one connected component of the fibre minus the base locus
  have hTW : T ⊆ pFibre f G y0 \ pBase f G := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := hTfib z hz
    refine ⟨?_, hz.2⟩
    rw [← pFibre_eq_of_pRing_eq G (hring y hy)]
    exact hzy
  have hcc := hconn.isPreconnected.subset_connectedComponentIn (hyT y0 hy0) hTW
  refine ⟨y0, hv y0 hy0, hy0, fun y hy => ⟨hv y hy, hring y hy, ?_⟩⟩
  exact (connectedComponentIn_eq (hcc (hyT y hy))).symm

theorem tSupp_memberOf_subset_pFibre (hX : NPVar X k f) [IsProper f] (G : PencilField f)
    (hG : G.IsPencil f) (y : CodimOne X) : tSupp (memberOf f G y) ⊆ pFibre f G y := by
  intro z hz
  simp only [tSupp, Set.mem_iUnion] at hz
  obtain ⟨y'', hy'', hz⟩ := hz
  have := closure_subset_pFibre hX G hG hy''.1 hz
  rwa [pFibre_eq_of_pRing_eq G hy''.2.1] at this

theorem eq_of_mem_closure {y y' : CodimOne X} (h : y.1 ∈ closure {y'.1}) : y = y' := by
  by_contra hne
  have hle : y.1 ≤ y'.1 := specializes_iff_mem_closure.mpr h
  have hlt : y.1 < y'.1 := lt_of_le_not_ge hle (fun h => hne (Subtype.ext (Specializes.antisymm h hle).eq))
  have := Order.coheight_strictAnti hlt (by rw [y'.2]; exact ENat.one_lt_top)
  rw [y.2, y'.2] at this
  exact lt_irrefl _ this

theorem memberOf_mem (hX : NPVar X k f) [IsProper f] (G : PencilField f) (hG : G.IsPencil f)
    {𝒟 : Set (Set (CodimOne X))} (h𝒟 : IsTPencilWith 𝒟 (pBase f G))
    (hgood : (GoodSet f G 𝒟).Infinite) {y0 : CodimOne X} (hy0 : pVertical f G y0) :
    memberOf f G y0 ∈ 𝒟 := by
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  set A := memberOf f G y0 with hAdef
  have hAfin : A.Finite := (finite_pComponents hX G hG hy0).subset (memberOf_subset_pComponents G y0)
  set C := tSupp A \ pBase f G with hCdef
  have hC : C = connectedComponentIn (pFibre f G y0 \ pBase f G) y0.1 := tSupp_memberOf_diff hX G hG hy0
  have hCconn : _root_.IsPreconnected C := by rw [hC]; exact isPreconnected_connectedComponentIn
  have hy0C : y0.1 ∈ C := ⟨by
    simp only [tSupp, Set.mem_iUnion]; exact ⟨y0, self_mem_memberOf G hy0, subset_closure rfl⟩,
    coheight_not_mem_pBase hX G hG y0⟩
  have hCW : C ⊆ pFibre f G y0 \ pBase f G := by rw [hC]; exact connectedComponentIn_subset _ _
  set 𝒟A := {D | D ∈ 𝒟 ∧ D ⊆ A} with h𝒟A
  have h𝒟Afin : 𝒟A.Finite := hAfin.finite_subsets.subset (fun D hD => hD.2)
  have hDclosed : ∀ D ∈ 𝒟, IsClosed (tSupp D) := fun D hD =>
    isClosed_tSupp (h𝒟.finite_nonempty D hD).1
  -- (i) every closed point of `C` lies on a member contained in `A`
  have hstep : ∀ x : X, IsClosed ({x} : Set X) → x ∈ C → ∃ D ∈ 𝒟A, x ∈ tSupp D := by
    intro x hx hxC
    obtain ⟨D, hD, hxD⟩ := h𝒟.cover x hx
    obtain ⟨y, hy, hyD, hDsub⟩ := exists_memberOf_supset hX G hG h𝒟 hgood hD
    have hsup : tSupp D ⊆ tSupp (memberOf f G y) := by
      intro z hz
      simp only [tSupp, Set.mem_iUnion] at hz ⊢
      obtain ⟨y', hy', hzy'⟩ := hz
      exact ⟨y', hDsub hy', hzy'⟩
    have hxM : x ∈ tSupp (memberOf f G y) := hsup hxD
    have hxFy : x ∈ pFibre f G y := tSupp_memberOf_subset_pFibre hX G hG y hxM
    have hxF0 : x ∈ pFibre f G y0 := (hCW hxC).1
    have hr : pRing f G y.1 = pRing f G y0.1 := by
      by_contra hne
      have := pFibre_inter_eq_pBase hX G hG hy hy0 hne
      exact hxC.2 (this ▸ ⟨hxFy, hxF0⟩)
    have h1 : x ∈ connectedComponentIn (pFibre f G y \ pBase f G) y.1 := by
      rw [← tSupp_memberOf_diff hX G hG hy]; exact ⟨hxM, hxC.2⟩
    have h2 : x ∈ connectedComponentIn (pFibre f G y0 \ pBase f G) y0.1 := hC ▸ hxC
    rw [pFibre_eq_of_pRing_eq G hr] at h1
    have hmem : memberOf f G y = A :=
      memberOf_eq_of_pRing_eq_of_cc G hr ((connectedComponentIn_eq h1).trans
        (connectedComponentIn_eq h2).symm |> fun h => by rw [pFibre_eq_of_pRing_eq G hr]; exact h)
    exact ⟨D, ⟨hD, fun y' hy' => hmem ▸ hDsub hy'⟩, hxD⟩
  -- (ii) the members inside `A` cover `C`
  have hUclosed : IsClosed (⋃ D ∈ 𝒟A, tSupp D) :=
    h𝒟Afin.isClosed_biUnion fun D hD => hDclosed D hD.1
  have hcov : ∀ z ∈ C, ∃ D ∈ 𝒟A, z ∈ tSupp D := by
    intro z hz
    by_contra hnot
    push Not at hnot
    have hlc : IsLocallyClosed (tSupp A ∩ ((pBase f G)ᶜ ∩ (⋃ D ∈ 𝒟A, tSupp D)ᶜ)) :=
      (isClosed_tSupp hAfin).isLocallyClosed.inter
        ((((isCodimTwo_pBase hX G hG).1.isOpen_compl).inter hUclosed.isOpen_compl).isLocallyClosed)
    obtain ⟨x, ⟨hxA, hxB, hxU⟩, hxc⟩ := nonempty_inter_closedPoints (X := X)
      (Z := tSupp A ∩ ((pBase f G)ᶜ ∩ (⋃ D ∈ 𝒟A, tSupp D)ᶜ))
      ⟨z, hz.1, hz.2, by
        simp only [Set.mem_compl_iff, Set.mem_iUnion]
        rintro ⟨D, hD, hzD⟩
        exact hnot D hD hzD⟩ hlc
    obtain ⟨D, hD, hxD⟩ := hstep x (mem_closedPoints_iff.mp hxc) ⟨hxA, hxB⟩
    exact hxU (Set.mem_biUnion hD hxD)
  -- (iii) one member contains `C`
  obtain ⟨D0, hD0, hy0D0⟩ := hcov y0.1 hy0C
  have hCsub : C ⊆ tSupp D0 := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨z, hzC, hzD0⟩ := hnot
    obtain ⟨D, hD, hzD⟩ := hcov z hzC
    have hDne : D ≠ D0 := fun h => hzD0 (h ▸ hzD)
    let t := tSupp D0
    let t' := ⋃ D ∈ {D | D ∈ 𝒟A ∧ D ≠ D0}, tSupp D
    have ht : IsClosed t := hDclosed D0 hD0.1
    have ht' : IsClosed t' :=
      (h𝒟Afin.subset (fun D hD => hD.1)).isClosed_biUnion fun D hD => hDclosed D hD.1.1
    have hcover : C ⊆ t ∪ t' := by
      intro w hw
      obtain ⟨D', hD', hwD'⟩ := hcov w hw
      by_cases h : D' = D0
      · left
        show w ∈ tSupp D0
        rw [← h]; exact hwD'
      · right
        exact Set.mem_biUnion (show D' ∈ {D | D ∈ 𝒟A ∧ D ≠ D0} from ⟨hD', h⟩) hwD'
    obtain ⟨w, hwC, hwt, hwt'⟩ := isPreconnected_closed_iff.mp hCconn t t' ht ht' hcover
      ⟨y0.1, hy0C, hy0D0⟩
      ⟨z, hzC, Set.mem_biUnion (show D ∈ {D | D ∈ 𝒟A ∧ D ≠ D0} from ⟨hD, hDne⟩) hzD⟩
    simp only [t', Set.mem_iUnion] at hwt'
    obtain ⟨D2, hD2, hwD2⟩ := hwt'
    exact hwC.2 (h𝒟.inter_subset D2 hD2.1.1 D0 hD0.1 hD2.2 ⟨hwD2, hwt⟩)
  -- (iv) that member is `A`
  have hAD0 : A ⊆ D0 := by
    intro y hy
    have hyC : y.1 ∈ C := ⟨by
      simp only [tSupp, Set.mem_iUnion]; exact ⟨y, hy, subset_closure rfl⟩,
      coheight_not_mem_pBase hX G hG y⟩
    have := hCsub hyC
    simp only [tSupp, Set.mem_iUnion] at this
    obtain ⟨y', hy', hyy'⟩ := this
    rw [eq_of_mem_closure hyy']; exact hy'
  have : D0 = A := Set.Subset.antisymm hD0.2 hAD0
  rw [← this]; exact hD0.1

theorem eq_pTPencil_of_infinite_aux (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) (𝒟 : Set (Set (CodimOne X))) (h𝒟 : IsTPencil 𝒟)
    (hinf : {y : CodimOne X | {y} ∈ 𝒟 ∧ {y} ∈ pTPencil f F}.Infinite) :
    𝒟 = pTPencil f F := by
  obtain ⟨G, -, hP, hc, hB, hT⟩ := exists_isRelClosed hX F hF
  rw [← hT] at hinf ⊢
  obtain ⟨B𝒟, h𝒟B⟩ := h𝒟
  have hgood := goodSet_infinite hX G hP hc hinf
  have hBeq := base_eq hX G hP h𝒟B hgood
  rw [hBeq] at h𝒟B
  ext D
  constructor
  · intro hD
    obtain ⟨y0, hy0, hyD, hsub⟩ := exists_memberOf_supset hX G hP h𝒟B hgood hD
    refine (mem_pTPencil_iff G D).mpr ⟨y0, hy0, ?_⟩
    by_contra hne
    have hA := memberOf_mem hX G hP h𝒟B hgood hy0
    have hy0D : y0.1 ∈ tSupp D := by
      simp only [tSupp, Set.mem_iUnion]; exact ⟨y0, hyD, subset_closure rfl⟩
    have hy0A : y0.1 ∈ tSupp (memberOf f G y0) := by
      simp only [tSupp, Set.mem_iUnion]
      exact ⟨y0, self_mem_memberOf G hy0, subset_closure rfl⟩
    exact coheight_not_mem_pBase hX G hP y0 (h𝒟B.inter_subset D hD _ hA hne ⟨hy0D, hy0A⟩)
  · intro hD
    obtain ⟨y0, hv, rfl⟩ := (mem_pTPencil_iff G D).mp hD
    exact memberOf_mem hX G hP h𝒟B hgood hv

end KLOS.Pcore

end
