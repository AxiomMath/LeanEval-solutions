module

public import LeanEval.Ore.Sporadic.CertKitOm.Decomp

/-!
# CertKitOm: Ore for an index-two subgroup `ker ε` of the certified group

The permutation group `Gp = ⟨A, B⟩` carries a homomorphism `ε : Gp → Z/2` with `ε A = 0`,
`ε B = 1`.  The class representatives lie in `ker ε` and their commutator witnesses are SLP words
with an even number of `B`'s (`parOK`).  Then, if the classes of `Gp` meeting `ker ε` cover
`|Gp| / 2` elements (`sumOK2`), every element of `ker ε` is a commutator of elements of `ker ε`.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitOm

open Equiv CFSG.LeanEval.Ore.Sporadic Finset
open scoped commutatorElement

variable {D : CertData} {Gp : Subgroup (P D.n)} {A B : P D.n}

/-! ### Class cover inside a normal subgroup -/

theorem class_cover_sub {G : Type*} [Group G] [Fintype G] (S : Subgroup G) [S.Normal] {m : ℕ}
    (g : Fin m → G) (N : Fin m → ℕ) (hS : ∀ k, g k ∈ S) (hne : ∀ k, g k ≠ 1)
    (hcent : ∀ k, Nat.card (Subgroup.centralizer ({g k} : Set G)) ≤ N k)
    (hnc : ∀ j k, j ≠ k → ¬ IsConj (g j) (g k))
    (hsum : Nat.card S ≤ 1 + ∑ k, Fintype.card G / N k) :
    ∀ x ∈ S, x = 1 ∨ ∃ k, IsConj (g k) x := by
  classical
  let C : Fin m → Finset G := fun k => univ.filter fun x => IsConj (g k) x
  have hC : ∀ k, Fintype.card G / N k ≤ (C k).card := by
    intro k
    have h1 := Subgroup.index_centralizer_eq_ncard (g k)
    have h2 := Subgroup.card_mul_index (Subgroup.centralizer ({g k} : Set G))
    have hset : conjugatesOf (g k) = ((C k : Finset G) : Set G) := by
      ext x
      simp only [C, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact Iff.rfl
    rw [hset, Set.ncard_coe_finset] at h1
    rw [h1, Nat.card_eq_fintype_card (α := G)] at h2
    have hpos : 0 < Nat.card (Subgroup.centralizer ({g k} : Set G)) := Nat.card_pos
    have hc := hcent k
    calc Fintype.card G / N k ≤ Fintype.card G / Nat.card (Subgroup.centralizer ({g k} : Set G)) :=
          Nat.div_le_div_left hc hpos
      _ = (C k).card := by
          rw [← h2, Nat.mul_comm, Nat.mul_div_cancel _ hpos]
  have hdisj : ∀ j k, j ≠ k → Disjoint (C j) (C k) := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro x hxj hxk
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hxj hxk
    exact hnc j k hjk (hxj.trans hxk.symm)
  have hone : ∀ k, (1 : G) ∉ C k := by
    intro k hk
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact hne k (isConj_one_right.1 hk.symm)
  let U : Finset G := insert 1 (univ.biUnion C)
  have hU : U.card = 1 + ∑ k, (C k).card := by
    unfold U
    rw [Finset.card_insert_of_notMem, Finset.card_biUnion]
    · omega
    · intro j _ k _ hjk; exact hdisj j k hjk
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact hone
  let SF : Finset G := univ.filter fun x => x ∈ S
  have hSF : SF.card = Nat.card S := by
    have : SF = (S : Set G).toFinset := by ext x; simp [SF]
    rw [this, Set.toFinset_card, Nat.card_eq_fintype_card]; rfl
  have hUS : U ⊆ SF := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, C,
      Finset.mem_filter] at hx
    simp only [SF, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | ⟨k, hk⟩
    · exact S.one_mem
    · obtain ⟨c, rfl⟩ := isConj_iff.1 hk
      exact Subgroup.Normal.conj_mem inferInstance _ (hS k) c
  have hle : SF.card ≤ U.card := by
    rw [hU, hSF]
    refine le_trans hsum ?_
    have := Finset.sum_le_sum (fun k (_ : k ∈ (univ : Finset (Fin m))) => hC k)
    omega
  have hUeq : U = SF := Finset.eq_of_subset_of_card_le hUS hle
  intro x hx
  have hxU : x ∈ U := by
    rw [hUeq]; simp [SF, hx]
  simp only [U, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, C,
    Finset.mem_filter] at hxU
  rcases hxU with h | ⟨k, hk⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, hk⟩

/-! ### SLP nodes with parity -/

/-- SLP validity with the value of `ε` on the nodes. -/
@[expose] def SlpValidE {n : ℕ} (E : Enc n) (Gp : Subgroup (P n)) (ε : Gp →* Multiplicative (ZMod 2))
    (L : List (ℕ × ℕ)) (Pl : List ℕ) : Prop :=
  L.length = Pl.length ∧ ∀ k, ∃ τ : Gp, E.PR (L.getD k (E.idC, E.idC)).1 τ.1 ∧
    E.PR (L.getD k (E.idC, E.idC)).2 τ.1⁻¹ ∧
    ε τ = Multiplicative.ofAdd ((Pl.getD k 0 : ℕ) : ZMod 2)

theorem neg_zmod2 (x : ZMod 2) : -x = x := by revert x; decide

theorem slpStepE {n : ℕ} {E : Enc n} {Gp : Subgroup (P n)} {ε : Gp →* Multiplicative (ZMod 2)}
    {L : List (ℕ × ℕ)} {Pl : List ℕ} (h : SlpValidE E Gp ε L Pl) (s : ℕ × ℕ × ℕ) :
    SlpValidE E Gp ε (L ++ [slpStep E L s])
      (Pl ++ [if s.1 = 0 then (Pl.getD s.2.1 0 + Pl.getD s.2.2 0) % 2 else Pl.getD s.2.1 0]) := by
  obtain ⟨hlen, hk⟩ := h
  refine ⟨by simp [hlen], fun k => ?_⟩
  by_cases hkl : k < L.length
  · have e1 : (L ++ [slpStep E L s]).getD k (E.idC, E.idC) = L.getD k (E.idC, E.idC) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hkl]
    have e2 : (Pl ++ [if s.1 = 0 then (Pl.getD s.2.1 0 + Pl.getD s.2.2 0) % 2
        else Pl.getD s.2.1 0]).getD k 0 = Pl.getD k 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hkl)]
    rw [e1, e2]; exact hk k
  · by_cases hke : k = L.length
    · subst hke
      have e1 : (L ++ [slpStep E L s]).getD L.length (E.idC, E.idC) = slpStep E L s := by
        simp [List.getD_eq_getElem?_getD]
      have e2 : (Pl ++ [if s.1 = 0 then (Pl.getD s.2.1 0 + Pl.getD s.2.2 0) % 2
          else Pl.getD s.2.1 0]).getD L.length 0 =
          (if s.1 = 0 then (Pl.getD s.2.1 0 + Pl.getD s.2.2 0) % 2 else Pl.getD s.2.1 0) := by
        simp [List.getD_eq_getElem?_getD, hlen]
      rw [e1, e2]
      obtain ⟨τ1, a1, b1, c1⟩ := hk s.2.1
      obtain ⟨τ2, a2, b2, c2⟩ := hk s.2.2
      unfold slpStep
      by_cases hs : s.1 = 0
      · simp only [hs, if_true]
        refine ⟨τ1 * τ2, E.mc_pr a1 a2, ?_, ?_⟩
        · rw [Subgroup.coe_mul, mul_inv_rev]; exact E.mc_pr b2 b1
        · rw [map_mul, c1, c2, ← ofAdd_add]
          congr 1
          push_cast
          rw [ZMod.natCast_mod]
          simp [Nat.cast_add]
      · simp only [hs, if_false]
        refine ⟨τ1⁻¹, b1, ?_, ?_⟩
        · rw [Subgroup.coe_inv, inv_inv]; exact a1
        · rw [map_inv, c1, ← ofAdd_neg, neg_zmod2]
    · refine ⟨1, ?_, ?_, ?_⟩
      · have : (L ++ [slpStep E L s]).getD k (E.idC, E.idC) = (E.idC, E.idC) := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (show (L ++ [slpStep E L s]).length ≤ k by simp; omega)]
        rw [this]; exact E.idC_pr
      · have : (L ++ [slpStep E L s]).getD k (E.idC, E.idC) = (E.idC, E.idC) := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (show (L ++ [slpStep E L s]).length ≤ k by simp; omega)]
        rw [this]; simp only [Subgroup.coe_one, inv_one]; exact E.idC_pr
      · have : (Pl ++ [if s.1 = 0 then (Pl.getD s.2.1 0 + Pl.getD s.2.2 0) % 2
            else Pl.getD s.2.1 0]).getD k 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
        rw [this]; simp

theorem slpEvalE {n : ℕ} {E : Enc n} {Gp : Subgroup (P n)} {ε : Gp →* Multiplicative (ZMod 2)}
    (prog : List (ℕ × ℕ × ℕ)) : ∀ (L : List (ℕ × ℕ)) (Pl : List ℕ), SlpValidE E Gp ε L Pl →
      SlpValidE E Gp ε (prog.foldl (fun L s => L ++ [slpStep E L s]) L)
        (prog.foldl (fun Pl s => Pl ++ [if s.1 = 0 then (Pl.getD s.2.1 0 + Pl.getD s.2.2 0) % 2
          else Pl.getD s.2.1 0]) Pl) := by
  induction prog with
  | nil => intro L Pl h; exact h
  | cons s prog ih => intro L Pl h; exact ih _ _ (slpStepE h s)


theorem Eall_validE (F : GenFacts D Gp A B) (ε : Gp →* Multiplicative (ZMod 2))
    (hAmem : A ∈ Gp) (hBmem : B ∈ Gp) (hεA : ε ⟨A, hAmem⟩ = 1)
    (hεB : ε ⟨B, hBmem⟩ = Multiplicative.ofAdd 1) :
    SlpValidE D.E Gp ε D.Eall D.parList := by
  unfold CertData.Eall CertData.parList slpEval
  apply slpEvalE
  refine ⟨rfl, fun k => ?_⟩
  simp only [CertData.E0]
  match k with
  | 0 => exact ⟨1, D.E.idC_pr, by simpa using D.E.idC_pr, by simp⟩
  | 1 => exact ⟨⟨A, hAmem⟩, F.hA, F.hAi, by simpa using hεA⟩
  | 2 => exact ⟨⟨B, hBmem⟩, F.hB, F.hBi, by simpa using hεB⟩
  | k + 3 =>
    refine ⟨1, ?_, ?_, ?_⟩
    · simpa using D.E.idC_pr
    · simpa using D.E.idC_pr
    · simp

theorem rep_spec_sub (F : GenFacts D Gp A B) (ε : Gp →* Multiplicative (ZMod 2))
    (hAmem : A ∈ Gp) (hBmem : B ∈ Gp) (hεA : ε ⟨A, hAmem⟩ = 1)
    (hεB : ε ⟨B, hBmem⟩ = Multiplicative.ofAdd 1)
    (hrep : (List.range D.K).all D.repOK = true) (hpar : D.parOK = true)
    (k : ℕ) (hk : k < D.K) :
    ∃ τ ∈ Gp, D.E.PR (D.repC k) τ ∧
      (∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τ ^ e)) ∧
      τ ≠ 1 ∧ D.ordL.getD k 1 ≤ D.pw ∧
      ∃ x y : Gp, ε x = 1 ∧ ε y = 1 ∧ τ = x.1 * y.1 * x.1⁻¹ * y.1⁻¹ := by
  have h := (List.all_eq_true.1 hrep) k (List.mem_range.2 hk)
  unfold CertData.repOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
    List.any_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hpw, h1⟩, ⟨y0, hy0, hne⟩⟩, hcomm⟩, hord⟩, -⟩ := h
  have hp := (List.all_eq_true.1 hpar) k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨τ, hτG, hτc, -⟩ := (Eall_valid F).getD (D.repNode.getD k 0)
  have hE := Eall_validE F ε hAmem hBmem hεA hεB
  obtain ⟨σx, hxc, hxd, hxε⟩ := hE.2 (D.xNode.getD k 0)
  obtain ⟨σy, hyc, hyd, hyε⟩ := hE.2 (D.yNode.getD k 0)
  have hmn := F.hmn
  have hrC : D.repC k = (D.Eall.getD (D.repNode.getD k 0) (D.E.idC, D.E.idC)).1 := by
    unfold CertData.repC; exact h1
  refine ⟨τ, hτG, by rw [hrC]; exact hτc, ?_, ?_, hord, σx, σy, ?_, ?_, ?_⟩
  · intro e he
    have := powL_spec hτc D.pw 0 D.E.idC (by rw [pow_zero]; exact D.E.idC_pr) e he
    rw [zero_add] at this
    rw [hpw]; exact this
  · intro h1'
    subst h1'
    have := D.E.dg_pr hτc (show y0 < D.n by simpa using hy0)
    rw [app_one] at this
    exact hne (by rw [this])
  · rw [hxε, hp.1]; simp
  · rw [hyε, hp.2]; simp
  · apply D.E.pr_unique (x := (D.Eall.getD (D.repNode.getD k 0) (D.E.idC, D.E.idC)).1) hτc
    rw [hcomm]
    have := D.E.mc_pr (D.E.mc_pr (D.E.mc_pr hxc hyc) hxd) hyd
    exact this


/-- **Index-two variant of the generic end of the pipeline.** -/
theorem ore_of_certs_sub (F : GpFacts D Gp A B) (ε : Gp →* Multiplicative (ZMod 2))
    (hAmem : A ∈ Gp) (hBmem : B ∈ Gp) (hεA : ε ⟨A, hAmem⟩ = 1)
    (hεB : ε ⟨B, hBmem⟩ = Multiplicative.ofAdd 1) (hlab : D.labInvOK = true)
    (hcov : D.coverOK = true) (hTs : D.TsOK = true) (hfx : D.fxOK = true)
    (hrep : (List.range D.K).all D.repOK = true) (hsum : D.sumOK2 = true)
    (hpar : D.parOK = true) (hcls : ∀ k < D.K, D.classOK k = true)
    (hpair : ∀ j k, j < D.K → k < D.K → j < k → D.pairOK j k = true ∨ D.sepOK j k = true) :
    ∀ s : Gp, ε s = 1 → ∃ x y : Gp, ε x = 1 ∧ ε y = 1 ∧ ⁅x, y⁆ = s := by
  classical
  haveI : Fintype Gp := Fintype.ofFinite _
  have hex : ∀ k : Fin D.K, ∃ τ ∈ Gp, D.E.PR (D.repC k) τ ∧
      (∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τ ^ e)) ∧ τ ≠ 1 ∧
      D.ordL.getD k 1 ≤ D.pw ∧ ∃ x y : Gp, ε x = 1 ∧ ε y = 1 ∧ τ = x.1 * y.1 * x.1⁻¹ * y.1⁻¹ :=
    fun k => rep_spec_sub F.toGenFacts ε hAmem hBmem hεA hεB hrep hpar k k.2
  choose τ hτG hτc hτP hτne hτo hτcomm using hex
  have hord : ∀ j k : Fin D.K, D.ordK j k ≤ D.pw := fun j k => max_le (hτo j) (hτo k)
  let g : Fin D.K → Gp := fun k => ⟨τ k, hτG k⟩
  have hcard : Fintype.card Gp = D.order := by
    rw [← Nat.card_eq_fintype_card]; exact F.card
  -- the kernel
  have hεne : ε ⟨B, hBmem⟩ ≠ 1 := by
    rw [hεB]; intro h
    have := Multiplicative.ofAdd.injective (h.trans (ofAdd_zero).symm)
    exact absurd this (by decide)
  have hker : 2 * Nat.card ε.ker ≤ D.order := by
    have h1 := Subgroup.card_mul_index ε.ker
    have h2 : 2 ≤ ε.ker.index := by
      have hne : ε.ker ≠ ⊤ := fun h => hεne (by
        have : (⟨B, hBmem⟩ : Gp) ∈ ε.ker := by rw [h]; trivial
        exact this)
      have := Subgroup.one_lt_index_of_ne_top hne
      omega
    rw [← F.card, ← h1]; nlinarith
  have hsumF : Nat.card ε.ker ≤ 1 + ∑ k : Fin D.K, Fintype.card Gp / D.Nk k.val := by
    rw [hcard]
    unfold CertData.sumOK2 at hsum
    have := of_decide_eq_true hsum
    omega
  have hnc : ∀ j k, j ≠ k → ¬ IsConj (g j) (g k) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact not_conj F hlab hcov hTs hfx j k j.2 k.2 (τ j) (τ k) (hτG j) (hτG k) (hτc j)
        (hτc k) (hτP j) (hτP k) (hord j k) (hpair j k j.2 k.2 h)
    · intro hc
      exact not_conj F hlab hcov hTs hfx k j k.2 j.2 (τ k) (τ j) (hτG k) (hτG j) (hτc k)
        (hτc j) (hτP k) (hτP j) (hord k j) (hpair k j k.2 j.2 h) hc.symm
  have hgk : ∀ k, g k ∈ ε.ker := by
    intro k
    obtain ⟨x, y, hx, hy, h⟩ := hτcomm k
    rw [MonoidHom.mem_ker]
    have : g k = ⁅x, y⁆ := Subtype.ext (by simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, g]; exact h)
    rw [this, map_commutatorElement, hx, hy]; simp
  have hcov' := class_cover_sub ε.ker g (fun k => D.Nk k.val) hgk
    (fun k h => hτne k (congrArg Subtype.val h))
    (fun k => cent_card F hlab hcov hTs hfx k k.2 (τ k) (hτG k) (hτc k) (hτP k) (hord k k)
      (hcls k k.2))
    hnc hsumF
  intro s hs
  rcases hcov' s hs with rfl | ⟨k, hk⟩
  · exact ⟨1, 1, by simp, by simp, by simp⟩
  · obtain ⟨c, hc⟩ := isConj_iff.1 hk
    obtain ⟨x, y, hx, hy, h⟩ := hτcomm k
    refine ⟨c * x * c⁻¹, c * y * c⁻¹, ?_, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, hx]
      simp [mul_comm]
    · rw [map_mul, map_mul, map_inv, hy]
      simp [mul_comm]
    · rw [← hc]
      apply Subtype.ext
      have : g k = ⁅x, y⁆ := Subtype.ext (by simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, g]; exact h)
      rw [this]
      simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]
      group

end CFSG.LeanEval.Ore.CertKitOm
