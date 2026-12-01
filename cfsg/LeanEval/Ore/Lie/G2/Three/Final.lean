module

public import LeanEval.Ore.Lie.G2.Three.ClassSum
public import LeanEval.Ore.Lie.G2.Three.Classes

public section

namespace CFSG.LeanEval.Ore.G2S

open Equiv CFSG.LeanEval.Ore.Sporadic

theorem rep_spec (hrep : (List.range 22).all repOK = true) (k : ℕ) (hk : k < 22) :
    ∃ τ ∈ Gp, cd τ = repC k ∧ (∀ e < 30, (PWlit.getD k []).getD e 0 = cd (τ ^ e)) ∧
      τ ≠ 1 ∧ ordL.getD k 1 ≤ 30 ∧
      ∃ x ∈ Gp, ∃ y ∈ Gp, τ = x * y * x⁻¹ * y⁻¹ := by
  have h := (List.all_eq_true.1 hrep) k (List.mem_range.2 hk)
  unfold repOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hpw, h1⟩, hne⟩, hcomm⟩, hord⟩ := h
  obtain ⟨τ, hτG, hτc, -⟩ := Eall_valid.getD (repNode.getD k 0)
  obtain ⟨σx, hxG, hxc, hxd⟩ := Eall_valid.getD (xNode.getD k 0)
  obtain ⟨σy, hyG, hyc, hyd⟩ := Eall_valid.getD (yNode.getD k 0)
  refine ⟨τ, hτG, ?_, ?_, ?_, hord, σx, hxG, σy, hyG, ?_⟩
  · unfold repC; rw [h1, hτc]
  · intro e he
    have := powL_getD (g := τ) 30 0 e he
    rw [pow_zero, cd_one, hτc, zero_add] at this
    rw [hpw, this]
  · intro h1'
    apply hne
    rw [← hτc, h1', cd_one]
  · apply cd_injective (n := 702)
    rw [hτc, hcomm]
    rw [cd_mul', cd_mul', cd_mul', hxc, hyc, hxd, hyd]

theorem getD_aux (L : List ℕ) (e : ℕ) (h : e < L.length) : L.getD e 0 = L[e] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem gpp_spec (τj τk : P702) (j k : ℕ)
    (hPj : ∀ e < 30, (PWlit.getD j []).getD e 0 = cd (τj ^ e))
    (hPk : ∀ e < 30, (PWlit.getD k []).getD e 0 = cd (τk ^ e)) (ho : ordK j k ≤ 30) :
    ∀ pr ∈ ((PWlit.getD j []).take (ordK j k)).zip ((PWlit.getD k []).take (ordK j k)),
      ∃ e : ℕ, pr = (cd (τj ^ e), cd (τk ^ e)) := by
  intro pr hpr
  obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.1 hpr
  rw [List.length_zip, List.length_take, List.length_take] at he
  have he30 : e < 30 := by omega
  refine ⟨e, ?_⟩
  rw [List.getElem_zip]
  simp only [List.getElem_take]
  have l1 : e < (PWlit.getD j []).length := by omega
  have l2 : e < (PWlit.getD k []).length := by omega
  have h1 : (PWlit.getD j [])[e] = (PWlit.getD j []).getD e 0 := (getD_aux _ _ l1).symm
  have h2 : (PWlit.getD k [])[e] = (PWlit.getD k []).getD e 0 := (getD_aux _ _ l2).symm
  rw [h1, h2, hPj e he30, hPk e he30]

theorem setup_pair [Finite Gp] (hlab : ∀ k < 4, labInvOK k = true) (hT : TData Gp Tset)
    (hTs : TsOK = true) (j k : ℕ) (τj τk : P702) (hj : cd τj = repC j)
    (hk : cd τk = repC k)
    (hPj : ∀ e < 30, (PWlit.getD j []).getD e 0 = cd (τj ^ e))
    (hPk : ∀ e < 30, (PWlit.getD k []).getD e 0 = cd (τk ^ e)) (ho : ordK j k ≤ 30) :
    Setup Gp τj τk (cfgK j k) := by
  have hTs' : ∀ i < 3, TsLit.getD i [] = TsOf i := by
    intro i hi
    unfold TsOK at hTs
    simpa using (List.all_eq_true.1 hTs) i (List.mem_range.2 hi)
  have := mkSetup hlab hT τj τk _ (gpp_spec τj τk j k hPj hPk ho) hTs'
  unfold cfgK
  rw [← hj, ← hk]
  exact this

theorem hA_of_classOK (k : ℕ) (h : classOK k = true) :
    ∀ i < 3, ∀ t ∈ (cfgK k k).Ts i, dg t i ∈ Ai k i ∨ (cfgK k k).condK i idC t = false ∨
      (cfgK k k).sub (2 - i) (i + 1) t = 0 := by
  intro i hi t ht
  unfold classOK at h
  have := (List.all_eq_true.1 ((List.all_eq_true.1 h) i (List.mem_range.2 hi))) t ht
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, List.contains_eq_any_beq,
    List.any_eq_true] at this
  rcases this with (⟨q, hq, hqe⟩ | h2) | h3
  · left; rw [hqe]; exact hq
  · right; left; exact h2
  · right; right; exact h3

theorem cent_card [Finite Gp] (hlab : ∀ k < 4, labInvOK k = true) (hT : TData Gp Tset)
    (hTs : TsOK = true) (k : ℕ) (τ : P702) (hτG : τ ∈ Gp) (hc : cd τ = repC k)
    (hP : ∀ e < 30, (PWlit.getD k []).getD e 0 = cd (τ ^ e)) (ho : ordK k k ≤ 30)
    (hcl : classOK k = true) :
    Nat.card (Subgroup.centralizer ({(⟨τ, hτG⟩ : Gp)} : Set Gp)) ≤ Nk k := by
  classical
  have S := setup_pair hlab hT hTs k k τ τ hc hc hP hP ho
  have hb := Cset_bound S (Ai k) (hA_of_classOK k hcl)
  have hb' : (Cset Gp τ 0).card ≤ Nk k := hb
  refine le_trans ?_ hb'
  let f : Subgroup.centralizer ({(⟨τ, hτG⟩ : Gp)} : Set Gp) → (Cset Gp τ 0 : Set P702) := fun c =>
    ⟨c.1.1, by
      rw [Finset.mem_coe, mem_Cset]
      refine ⟨c.1.2, ?_, fun j hj => absurd hj (by omega)⟩
      have := Subgroup.mem_centralizer_iff.1 c.2 ⟨τ, hτG⟩ (Set.mem_singleton _)
      exact (congrArg Subtype.val this).symm⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : a.1.1 = b.1.1 := congrArg (fun z : (Cset Gp τ 0 : Set P702) => z.1) hab
    exact Subtype.ext (Subtype.ext h1)
  have := Nat.card_le_card_of_injective f hinj
  simpa using this

theorem cntL_conj (hlab : ∀ k < 4, labInvOK k = true) (h σ : P702) (hh : h ∈ Gp) (l : ℕ) :
    cntL (cd (h * σ * h⁻¹)) l = cntL (cd σ) l := by
  classical
  unfold cntL
  have hinv : h⁻¹ ∈ Gp := Gp.inv_mem hh
  have e1 : ∀ p, app h⁻¹ (app (h * σ * h⁻¹) p) = app σ (app h⁻¹ p) := by
    intro p; simp only [app_mul]; rw [app_inv_app]
  have e2 : ∀ q, app (h * σ * h⁻¹) (app h q) = app h (app σ q) := by
    intro q; simp only [app_mul]; rw [app_inv_app]
  refine Finset.card_bij' (fun p _ => app h⁻¹ p) (fun q _ => app h q) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    obtain ⟨hp1, hp2⟩ := hp
    refine ⟨app_lt _ hp1, ?_⟩
    rw [dg_cd _ (app_lt _ hp1)]
    rw [dg_cd _ hp1] at hp2
    rw [← hp2, ← lab_inv_Gp hlab h⁻¹ hinv p _ hp1 (app_lt _ hp1), e1]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
    obtain ⟨hq1, hq2⟩ := hq
    refine ⟨app_lt _ hq1, ?_⟩
    rw [dg_cd _ (app_lt _ hq1), e2]
    rw [dg_cd _ hq1] at hq2
    rw [← hq2, lab_inv_Gp hlab h hh q _ hq1 (app_lt _ hq1)]
  · intro p hp; exact app_app_inv h p
  · intro q hq; exact app_inv_app h q

theorem not_conj [Finite Gp] (hlab : ∀ k < 4, labInvOK k = true) (hT : TData Gp Tset)
    (hTs : TsOK = true) (hprof : profOK = true) (j k : ℕ) (hj22 : j < 22) (hk22 : k < 22)
    (τj τk : P702) (hjG : τj ∈ Gp) (hkG : τk ∈ Gp)
    (hj : cd τj = repC j) (hk : cd τk = repC k)
    (hPj : ∀ e < 30, (PWlit.getD j []).getD e 0 = cd (τj ^ e))
    (hPk : ∀ e < 30, (PWlit.getD k []).getD e 0 = cd (τk ^ e)) (ho : ordK j k ≤ 30)
    (hp : pairOK j k = true) : ¬ IsConj (⟨τj, hjG⟩ : Gp) ⟨τk, hkG⟩ := by
  intro hconj
  obtain ⟨c, hc⟩ := isConj_iff.1 hconj
  have hconj' : c.1 * τj * c.1⁻¹ = τk := by
    have := congrArg Subtype.val hc
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using this
  unfold pairOK at hp
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp
  rcases hp with hp | hp
  · apply hp
    have pj : ProfLit.getD j [] = profOf j := by
      have := (List.all_eq_true.1 hprof) j (List.mem_range.2 hj22)
      simpa using this
    have pk : ProfLit.getD k [] = profOf k := by
      have := (List.all_eq_true.1 hprof) k (List.mem_range.2 hk22)
      simpa using this
    rw [pj, pk]
    unfold profOf
    refine List.map_congr_left fun e he => ?_
    refine List.map_congr_left fun l _ => ?_
    have he' : e < 14 := List.mem_range.1 he
    rw [hPj e (by omega), hPk e (by omega), ← hconj']
    rw [conj_pow]
    exact (cntL_conj hlab c.1 (τj ^ e) c.2 l).symm
  · have S := setup_pair hlab hT hTs j k τj τk hj hk hPj hPk ho
    refine no_transporter S (by simpa using hp) ⟨c.1, c.2, ?_⟩
    calc c.1 * τj = c.1 * τj * c.1⁻¹ * c.1 := by group
      _ = τk * c.1 := by rw [hconj']

/-- Ore's statement for the order-`4245696` permutation model `Gp` of `G₂(3)`, given the kernel-checked certificate predicates (labelling, transversals, class representatives, class sums and pairwise product checks). -/
theorem ore_Gp [Finite Gp] (hcardGp : Nat.card Gp = 4245696) (hlab : ∀ k < 4, labInvOK k = true)
    (hT : TData Gp Tset) (hTs : TsOK = true) (hprof : profOK = true)
    (hrep : (List.range 22).all repOK = true)
    (hsum : sumOK = true) (hcls : ∀ k < 22, classOK k = true)
    (hpair : ∀ j k, j < 22 → k < 22 → j < k → pairOK j k = true) :
    commutatorSet Gp = Set.univ := by
  classical
  haveI : Fintype Gp := Fintype.ofFinite _
  have hex : ∀ k : Fin 22, ∃ τ ∈ Gp, cd τ = repC k ∧
      (∀ e < 30, (PWlit.getD k []).getD e 0 = cd (τ ^ e)) ∧ τ ≠ 1 ∧ ordL.getD k 1 ≤ 30 ∧
      ∃ x ∈ Gp, ∃ y ∈ Gp, τ = x * y * x⁻¹ * y⁻¹ := fun k => rep_spec hrep k k.2
  choose τ hτG hτc hτP hτne hτo hτcomm using hex
  have hord : ∀ j k : Fin 22, ordK j k ≤ 30 := fun j k => max_le (hτo j) (hτo k)
  let g : Fin 22 → Gp := fun k => ⟨τ k, hτG k⟩
  have hcard : Fintype.card Gp = 4245696 := by
    rw [← Nat.card_eq_fintype_card]; exact hcardGp
  have hsumF : Fintype.card Gp ≤ 1 + ∑ k : Fin 22, Fintype.card Gp / Nk k.val := by
    rw [hcard]
    unfold sumOK at hsum
    simpa using hsum
  have hnc : ∀ j k, j ≠ k → ¬ IsConj (g j) (g k) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact not_conj hlab hT hTs hprof j k j.2 k.2 (τ j) (τ k) (hτG j) (hτG k) (hτc j) (hτc k) (hτP j) (hτP k)
        (hord j k) (hpair j k j.2 k.2 h)
    · intro hc
      exact not_conj hlab hT hTs hprof k j k.2 j.2 (τ k) (τ j) (hτG k) (hτG j) (hτc k) (hτc j) (hτP k) (hτP j)
        (hord k j) (hpair k j k.2 j.2 h) hc.symm
  have hcov := class_cover_g2 g (fun k => Nk k.val)
    (fun k h => hτne k (congrArg Subtype.val h))
    (fun k => cent_card hlab hT hTs k (τ k) (hτG k) (hτc k) (hτP k) (hord k k) (hcls k k.2))
    hnc hsumF
  refine ore_of_class_cover_g2 g hcov fun k => ?_
  obtain ⟨x, hx, y, hy, h⟩ := hτcomm k
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext ?_⟩
  simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, g]
  exact h.symm

end CFSG.LeanEval.Ore.G2S
