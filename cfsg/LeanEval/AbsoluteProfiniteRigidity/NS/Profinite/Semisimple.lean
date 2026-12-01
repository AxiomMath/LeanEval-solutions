module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Profinite.Basics
public import LeanEval.AbsoluteProfiniteRigidity.NS.Profinite.AlmostSimple
public import LeanEval.AbsoluteProfiniteRigidity.NS.Profinite.Semisimple.Alg

/-!
# The semisimple step (node R6)

See BLUEPRINT.md §R6 for the argument (a variant of 2012, proof of Thm 5.1, avoiding quotients).
-/

public section

open scoped Pointwise

namespace NikolovSegal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **R6-Z.** If `L` is dense normal, `D` normal with `L ⊔ D = ⊤` and `L ⊓ D` closed, then
`G ⧸ L` is abelian, i.e. `G' ≤ L`. -/
theorem commutator_le_of_dense_of_inf_closed (L D : Subgroup G) [L.Normal] [D.Normal]
    (hL : Dense (L : Set G)) (hLD : L ⊔ D = ⊤) (hc : IsClosed ((L ⊓ D : Subgroup G) : Set G)) :
    commutator G ≤ L := by
  have hC : IsClosed {m : G | ∀ d ∈ D, m * d * m⁻¹ * d⁻¹ ∈ ((L ⊓ D : Subgroup G) : Set G)} := by
    have : {m : G | ∀ d ∈ D, m * d * m⁻¹ * d⁻¹ ∈ ((L ⊓ D : Subgroup G) : Set G)} =
        ⋂ d ∈ (D : Set G), (fun m : G => m * d * m⁻¹ * d⁻¹) ⁻¹' ((L ⊓ D : Subgroup G) : Set G) := by
      ext m; simp
    rw [this]
    exact isClosed_biInter fun d _ => hc.preimage (by fun_prop)
  have hLC : (L : Set G) ⊆ {m : G | ∀ d ∈ D, m * d * m⁻¹ * d⁻¹ ∈ ((L ⊓ D : Subgroup G) : Set G)} :=
    fun m hm d hd => comm_mem_inf hm hd
  have hall : ∀ m : G, ∀ d ∈ D, m * d * m⁻¹ * d⁻¹ ∈ L := by
    intro m d hd
    have : m ∈ closure (L : Set G) := by rw [hL.closure_eq]; trivial
    exact (hC.closure_subset_iff.2 hLC this d hd).1
  rw [commutator, Subgroup.commutator_le]
  intro a _ b _
  have ha : a ∈ L ⊔ D := by rw [hLD]; trivial
  have hb : b ∈ L ⊔ D := by rw [hLD]; trivial
  obtain ⟨l1, hl1, d1, hd1, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 ha
  obtain ⟨l2, hl2, d2, hd2, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hb
  have key := hall d1 d2 hd2
  rw [commutatorElement_def, ← QuotientGroup.eq_one_iff]
  rw [← QuotientGroup.eq_one_iff] at key
  have e1 : ((l1 : G) : G ⧸ L) = 1 := (QuotientGroup.eq_one_iff _).2 hl1
  have e2 : ((l2 : G) : G ⧸ L) = 1 := (QuotientGroup.eq_one_iff _).2 hl2
  simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e1, e2] using key

lemma isMulCommutative_of_commutator_le (L : Subgroup G) [L.Normal] (h : commutator G ≤ L) :
    IsMulCommutative (G ⧸ L) := by
  refine ⟨⟨fun (x y : G ⧸ L) => ?_⟩⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  have : a * b * a⁻¹ * b⁻¹ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  have h2 := (QuotientGroup.eq_one_iff _).2 (h this)
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one,
    mul_inv_eq_iff_eq_mul] at h2
  simpa using h2

lemma continuous_prodFin_ss : ∀ n : ℕ, Continuous (fun x : Fin n → G => prodFin x)
  | 0 => by simpa [prodFin] using (continuous_const : Continuous fun _ : Fin 0 → G => (1 : G))
  | n + 1 => by
    have : (fun x : Fin (n + 1) → G => prodFin x) = fun x => x 0 * prodFin (fun i => x i.succ) := by
      funext x; simp [prodFin, List.ofFn_succ]
    rw [this]
    exact (continuous_apply 0).mul
      ((continuous_prodFin_ss n).comp (continuous_pi fun i => continuous_apply i.succ))

/-- The set of open normal subgroups with almost simple quotient. -/
abbrev AQ (G : Type u) [Group G] [TopologicalSpace G] : Type u :=
  {T : Subgroup G // IsOpen (T : Set G) ∧ IsAlmostSimpleQuot T}

lemma profG0_eq : profG0 G = ⨅ i : AQ G, i.1 := by
  apply le_antisymm
  · exact le_iInf fun i => iInf_le_of_le i.1 (iInf_le_of_le i.2.1 (iInf_le_of_le i.2.2 le_rfl))
  · exact le_iInf fun T => le_iInf fun hT => le_iInf fun hA =>
      iInf_le_of_le ⟨T, hT, hA⟩ le_rfl

/-- **R6.** Given inputs P and O: a dense normal subgroup `L` of finite index with
`G ⧸ L` non-abelian simple cannot contain `G₀`. -/
theorem false_of_profG0_le (hP : PowerWidthSimple.{u}) (hO : OutDerivedBound.{u}) {d : ℕ}
    (hG : TopFG G d) (L : Subgroup G) [L.Normal] [L.FiniteIndex] (hL : Dense (L : Set G))
    (hs : IsSimpleGroup (G ⧸ L)) (hna : ¬ IsMulCommutative (G ⧸ L))
    (h0 : profG0 G ≤ L) : False := by
  classical
  haveI := t2Space_of_profinite (G := G)
  obtain ⟨ℓ, hℓ⟩ := hO
  set q := Nat.card (G ⧸ L) with hq
  haveI : Finite (G ⧸ L) := Subgroup.finite_quotient_of_finiteIndex
  have hqpos : 0 < q := Nat.card_pos
  obtain ⟨B, h, hPB⟩ := hP q hqpos
  have hnormal : ∀ i : AQ G, i.1.Normal := fun i => i.2.2.fst
  have hfinidx : ∀ i : AQ G, i.1.index ≠ 0 := fun i => by
    haveI : Finite (G ⧸ i.1) := Subgroup.quotient_finite_of_isOpen _ i.2.1
    exact Subgroup.index_ne_zero_of_finite
  choose K hKA hKd hKp using fun i : AQ G =>
    exists_K (ℓ := ℓ) (q := q) (B := B) (h := h) hℓ hPB i.2.2 (hfinidx i)
  have hKn : ∀ i, (K i).Normal := fun i => (hKA i).normal_K
  have hKo : ∀ i, IsOpen ((K i : Subgroup G) : Set G) := fun i =>
    Subgroup.isOpen_mono (hKA i).le i.2.1
  -- D
  set D : Subgroup G := ⨅ i : AQ G, K i with hD
  haveI hDn : D.Normal := Subgroup.normal_iInf_normal hKn
  have hDc : IsClosed (D : Set G) := by
    rw [hD, Subgroup.coe_iInf]
    exact isClosed_iInter fun i => Subgroup.isClosed_of_isOpen _ (hKo i)
  have hDd : derivedSeries G ℓ ≤ D := le_iInf fun i => hKd i
  have hLD : L ⊔ D = ⊤ := sup_eq_top_of_simple hs hna ℓ hDd
  -- small quotients
  have hsmall_fin : {i : AQ G | i.1.index ≤ B.factorial}.Finite := by
    have := finite_openNormal_index_le hG B.factorial
    refine (this.preimage Subtype.val_injective.injOn).subset ?_
    intro i hi
    exact ⟨hnormal i, i.2.1, hi⟩
  set smallF : Finset (AQ G) := hsmall_fin.toFinset with hsmallF
  have hmemS : ∀ i : AQ G, i ∈ smallF ↔ i.1.index ≤ B.factorial := fun i => by
    simp [hsmallF]
  set W : Subgroup G := ⨅ j : smallF, j.1.1 with hW
  haveI hWn : W.Normal := Subgroup.normal_iInf_normal fun j => hnormal j.1
  have hWo : IsOpen (W : Set G) := by
    rw [hW, Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun j => j.1.2.1
  have hWle : ∀ i : AQ G, i ∈ smallF → W ≤ i.1 := fun i hi =>
    iInf_le (fun j : smallF => j.1.1) ⟨i, hi⟩
  have hWT : ∀ i : AQ G, i ∉ smallF → ¬ W ≤ i.1 := by
    intro i hi hle
    obtain ⟨j, hj⟩ := ASQ.exists_eq_of_iInf_le_fintype (ι := smallF) (T := fun j => j.1.1)
      (K := fun j => K j.1) (fun j => hKA j.1) (hKA i) ℓ (fun j => hKd j.1) hle
    exact hi (by
      have : j.1 = i := Subtype.ext hj
      exact this ▸ j.2)
  -- E
  set E : Subgroup G := D ⊓ W with hE
  haveI hEn : E.Normal := inferInstance
  have hEc : IsClosed (E : Set G) := hDc.inter (Subgroup.isClosed_of_isOpen _ hWo)
  have hEK : ∀ i : AQ G, i ∉ smallF → E ≤ K i ∧ E ⊔ i.1 = K i := fun i hi =>
    ⟨inf_le_left.trans (iInf_le _ i),
      ASQ.inf_sup_eq (hKA i) ℓ hDd (iInf_le _ i) (hWT i hi)⟩
  have hpowL : ∀ y : G, y ^ q ∈ L := fun y => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact pow_card_eq_one'
  -- Step 3
  have hG0 : IsClosed ((profG0 G : Subgroup G) : Set G) := by
    rw [profG0_eq, Subgroup.coe_iInf]
    exact isClosed_iInter fun i => Subgroup.isClosed_of_isOpen _ i.2.1
  have hEL : E ≤ L := by
    intro g hg
    let Y : Set G := (fun p : (Fin h → G) × G => (prodFin fun k => p.1 k ^ q) * p.2) ''
      (Set.pi Set.univ (fun _ => (E : Set G)) ×ˢ ((profG0 G : Subgroup G) : Set G))
    have hYc : IsCompact Y := by
      refine IsCompact.image (IsCompact.prod ?_ hG0.isCompact) ?_
      · exact isCompact_univ_pi fun _ => hEc.isCompact
      · exact ((continuous_prodFin_ss h).comp (continuous_pi fun k =>
          ((continuous_apply k).comp continuous_fst).pow q)).mul continuous_snd
    have hYL : Y ⊆ L := by
      rintro _ ⟨⟨x, c⟩, ⟨hx, hc⟩, rfl⟩
      exact L.mul_mem (prodFin_mem L _ fun k => hpowL _) (h0 hc)
    refine hYL (mem_of_forall_openNormal hYc.isClosed ?_)
    intro U hUn hUo
    set V : Set G := ((profG0 G : Subgroup G) : Set G) * (U : Set G) with hV
    have hVo : IsOpen V := hUo.mul_left
    have hsub : ((⨅ i : AQ G, i.1 : Subgroup G) : Set G) ⊆ V := by
      intro z hz
      rw [← profG0_eq] at hz
      exact ⟨z, hz, 1, U.one_mem, mul_one z⟩
    obtain ⟨F, hF⟩ := exists_finset_iInf_le (fun i : AQ G => i.1) (fun i => i.2.1) V hVo hsub
    have hgK : ∀ j : ↥(F \ smallF), g ∈ K j.1 := fun j =>
      (hEK j.1 (Finset.mem_sdiff.1 j.2).2).1 hg
    obtain ⟨x, hxE, hx⟩ := exists_prod_pow (q := q) (h := h) (ι := ↥(F \ smallF))
      (T := fun j => j.1.1) (K := fun j => K j.1) (fun j => hKA j.1)
      (fun a b hab => Subtype.ext (Subtype.ext hab)) E
      (fun j => hEK j.1 (Finset.mem_sdiff.1 j.2).2)
      (fun j => hKp j.1 (by
        have := (hmemS j.1).not.1 (Finset.mem_sdiff.1 j.2).2
        exact not_le.1 this)) hgK
    have hPE : (prodFin fun k => x k ^ q) ∈ E := prodFin_mem E _ fun k => E.pow_mem (hxE k) q
    have hz : (prodFin fun k => x k ^ q)⁻¹ * g ∈ ((⨅ i ∈ F, i.1 : Subgroup G) : Set G) := by
      simp only [SetLike.mem_coe, Subgroup.mem_iInf]
      intro i hi
      by_cases hs' : i ∈ smallF
      · exact hWle i hs' (E.mul_mem (E.inv_mem hPE) hg).2
      · exact hx ⟨i, Finset.mem_sdiff.2 ⟨hi, hs'⟩⟩
    obtain ⟨c, hc, u, hu, hcu⟩ := hF hz
    refine ⟨(prodFin fun k => x k ^ q) * c, ⟨(x, c), ⟨fun k _ => hxE k, hc⟩, rfl⟩, u, hu, ?_⟩
    have hcu' : c * u = (prodFin fun k => x k ^ q)⁻¹ * g := hcu
    rw [mul_assoc, hcu']; simp
  -- Step 4
  have hJ : IsClosed ((L ⊓ D : Subgroup G) : Set G) := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hxD : x ∈ D := closure_minimal (fun y (hy : y ∈ ((L ⊓ D : Subgroup G) : Set G)) => (hy.2 : y ∈ D)) hDc hx
    have ho : IsOpen ((fun y : G => x⁻¹ * y) ⁻¹' (W : Set G)) :=
      (continuous_const.mul continuous_id).isOpen_preimage _ hWo
    obtain ⟨j, hjW, hjJ⟩ := mem_closure_iff.1 hx _ ho (by simpa using W.one_mem)
    have hmem : x⁻¹ * j ∈ E := ⟨D.mul_mem (D.inv_mem hxD) hjJ.2, hjW⟩
    have : x = j * (x⁻¹ * j)⁻¹ := by group
    rw [this]
    exact (L ⊓ D).mul_mem hjJ ((L ⊓ D).inv_mem ⟨hEL hmem, hmem.1⟩)
  exact hna (isMulCommutative_of_commutator_le L
    (commutator_le_of_dense_of_inf_closed L D hL hLD hJ))

end NikolovSegal
