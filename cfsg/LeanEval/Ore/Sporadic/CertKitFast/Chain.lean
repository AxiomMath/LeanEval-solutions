module

public import LeanEval.Ore.Sporadic.CertKitFast.Data
public import LeanEval.Ore.Sporadic.CertKitFast.ClassSum

/-!
# CertKitFast: from chain facts and Boolean checks to Ore

`ore_of_certs` is the generic end of the pipeline.  Its hypotheses are the chain facts about the
permutation group `Gp = ⟨A, B⟩ ≤ Sym(n)` (`orb`, `base`, `card`: supplied by a corpus
Schreier–Sims certificate, or by `GpFacts.ofDecomp` from `|Gp| ≤ order`) and the kernel-checked
Booleans of `CertData`.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast

open Equiv CFSG.LeanEval.Ore.Sporadic

/-- Generator facts about `Gp = ⟨A, B⟩ ≤ Sym(n)`. -/
structure GenFacts (D : CertData) (Gp : Subgroup (P D.n)) (A B : P D.n) : Prop where
  hmn : D.m ≤ D.n
  closure : Gp = Subgroup.closure {A, B}
  hA : D.E.PR D.CA A
  hAi : D.E.PR D.CAi A⁻¹
  hB : D.E.PR D.CB B
  hBi : D.E.PR D.CBi B⁻¹

/-- Chain and generator facts about `Gp` that the corpus must supply (or `GpFacts.ofDecomp`
derives from `|Gp| ≤ order`). -/
structure GpFacts (D : CertData) (Gp : Subgroup (P D.n)) (A B : P D.n) : Prop
    extends GenFacts D Gp A B where
  /-- `x ∈ Gp` fixing base points `< i` maps base point `i` into the orbit list `Olit i`. -/
  orb : ∀ i < D.m, ∀ x ∈ Gp, (∀ j < i, app x j = j) → app x i ∈ D.Olit.getD i []
  /-- `x ∈ Gp` fixing the base is trivial. -/
  base : ∀ x ∈ Gp, (∀ j < D.m, app x j = j) → x = 1
  card : Nat.card Gp = D.order

variable {D : CertData} {Gp : Subgroup (P D.n)} {A B : P D.n}

theorem Eall_valid (F : GenFacts D Gp A B) : SlpValid D.E Gp D.Eall := by
  apply slpEval_valid
  unfold SlpValid
  intro e he
  simp only [CertData.E0, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨1, Gp.one_mem, D.E.idC_pr, by rw [inv_one]; exact D.E.idC_pr⟩
  · exact ⟨A, by rw [F.closure]; exact Subgroup.subset_closure (by simp), F.hA, F.hAi⟩
  · exact ⟨B, by rw [F.closure]; exact Subgroup.subset_closure (by simp), F.hB, F.hBi⟩

theorem TsOf_mem (F : GenFacts D Gp A B) (t i : ℕ) (ht : t ∈ D.TsOf i) :
    ∃ τ ∈ Gp, D.E.PR t τ := by
  unfold CertData.TsOf at ht
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht
  obtain ⟨τ, h1, h2, -⟩ := (Eall_valid F).getD k
  exact ⟨τ, h1, h2⟩

theorem labInv_gens (F : GenFacts D Gp A B) (h : D.labInvOK = true) : ∀ p q, p < D.n → q < D.n →
    D.lab (app A p) (app A q) = D.lab p q ∧ D.lab (app B p) (app B q) = D.lab p q := by
  unfold CertData.labInvOK CertData.labInvRow at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  intro p q hp hq
  have h1 := h p hp q hq
  rw [← D.E.dg_pr F.hA hp, ← D.E.dg_pr F.hA hq, ← D.E.dg_pr F.hB hp, ← D.E.dg_pr F.hB hq]
  exact h1

/-- The data of a class pair, bundled for `Setup`. -/
theorem mkSetup (F : GpFacts D Gp A B) (hlab : D.labInvOK = true) (hcov : D.coverOK = true)
    (hTs : D.TsOK = true) (g g2 : P D.n) (GPP : List (ℕ × ℕ)) (FX : List (List ℕ × List ℕ))
    (cg cg2 : ℕ) (hg : D.E.PR cg g) (hg2 : D.E.PR cg2 g2)
    (hGPP : ∀ pr ∈ GPP, ∃ e : ℕ, D.E.PR pr.1 (g ^ e) ∧ D.E.PR pr.2 (g2 ^ e))
    (hFX : ∀ fp ∈ FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < D.n) ∧
      (∀ y ∈ fp.2, y < D.n) ∧ (∀ y < D.n, (y ∈ fp.1 ↔ app (g ^ e) y = y)) ∧
      (∀ y < D.n, (y ∈ fp.2 ↔ app (g2 ^ e) y = y))) :
    Setup Gp g g2 (D.mkCfg GPP FX cg cg2) := by
  have hTs' : ∀ i < D.m, D.TsLit.getD i [] = D.TsOf i := by
    intro i hi
    unfold CertData.TsOK CertData.TsLevel at hTs
    simpa using (List.all_eq_true.1 hTs) i (List.mem_range.2 hi)
  refine ⟨F.hmn, hGPP, hFX, hg, hg2, ?_, ?_, ?_, F.base⟩
  · show ∀ σ ∈ Gp, ∀ p q, p < D.n → q < D.n → D.lab (app σ p) (app σ q) = D.lab p q
    rw [F.closure]
    exact lab_inv_of_gens D.lab (fun p q hp hq => (labInv_gens F.toGenFacts hlab p q hp hq).1)
      (fun p q hp hq => (labInv_gens F.toGenFacts hlab p q hp hq).2)
  · intro i hi t ht
    exact TsOf_mem F.toGenFacts t i (by rw [← hTs' i hi]; exact ht)
  · intro i hi x hx hfix
    have hmem := F.orb i hi x hx hfix
    unfold CertData.coverOK at hcov
    simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hcov
    obtain ⟨t, ht, hti, htj⟩ := hcov i hi _ hmem
    obtain ⟨τ, hτ, hτpr⟩ := TsOf_mem F.toGenFacts t i ht
    have hmn := F.hmn
    refine ⟨τ, hτ, t, ?_, hτpr, fun j hj => ?_, ?_⟩
    · show t ∈ D.TsLit.getD i []
      rw [hTs' i hi]; exact ht
    · rw [← D.E.dg_pr hτpr (by omega)]; exact htj j hj
    · rw [← D.E.dg_pr hτpr (by omega), hti]

theorem powL_spec {n : ℕ} {E : Enc n} {g : P n} {c : ℕ} (hc : E.PR c g) :
    ∀ (j m : ℕ) (cur : ℕ), E.PR cur (g ^ m) → ∀ e < j,
      E.PR ((powL E c j cur).getD e 0) (g ^ (m + e)) := by
  intro j
  induction j with
  | zero => intro m cur _ e h; omega
  | succ j ih =>
    intro m cur hcur e h
    cases e with
    | zero => simpa [powL] using hcur
    | succ e =>
      have h2 := ih (m + 1) (E.mc c cur) (by rw [pow_succ']; exact E.mc_pr hc hcur) e (by omega)
      have e1 : powL E c (j + 1) cur = cur :: powL E c j (E.mc c cur) := rfl
      rw [e1, List.getD_cons_succ, show m + (e + 1) = m + 1 + e by omega]
      exact h2

theorem rep_spec (F : GenFacts D Gp A B) (hrep : (List.range D.K).all D.repOK = true)
    (k : ℕ) (hk : k < D.K) :
    ∃ τ ∈ Gp, D.E.PR (D.repC k) τ ∧
      (∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τ ^ e)) ∧
      τ ≠ 1 ∧ D.ordL.getD k 1 ≤ D.pw ∧
      ∃ x ∈ Gp, ∃ y ∈ Gp, τ = x * y * x⁻¹ * y⁻¹ := by
  have h := (List.all_eq_true.1 hrep) k (List.mem_range.2 hk)
  unfold CertData.repOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
    List.any_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hpw, h1⟩, ⟨y0, hy0, hne⟩⟩, hcomm⟩, hord⟩, -⟩ := h
  obtain ⟨τ, hτG, hτc, -⟩ := (Eall_valid F).getD (D.repNode.getD k 0)
  obtain ⟨σx, hxG, hxc, hxd⟩ := (Eall_valid F).getD (D.xNode.getD k 0)
  obtain ⟨σy, hyG, hyc, hyd⟩ := (Eall_valid F).getD (D.yNode.getD k 0)
  have hmn := F.hmn
  have hrC : D.repC k = (D.Eall.getD (D.repNode.getD k 0) (D.E.idC, D.E.idC)).1 := by
    unfold CertData.repC; exact h1
  refine ⟨τ, hτG, by rw [hrC]; exact hτc, ?_, ?_, hord, σx, hxG, σy, hyG, ?_⟩
  · intro e he
    have := powL_spec hτc D.pw 0 D.E.idC (by rw [pow_zero]; exact D.E.idC_pr) e he
    rw [zero_add] at this
    rw [hpw]; exact this
  · intro h1'
    subst h1'
    have := D.E.dg_pr hτc (show y0 < D.n by simpa using hy0)
    rw [app_one] at this
    exact hne (by rw [this])
  · apply D.E.pr_unique (x := (D.Eall.getD (D.repNode.getD k 0) (D.E.idC, D.E.idC)).1) hτc
    rw [hcomm]
    have := D.E.mc_pr (D.E.mc_pr (D.E.mc_pr hxc hyc) hxd) hyd
    exact this

theorem getD_aux (L : List ℕ) (e : ℕ) (h : e < L.length) : L.getD e 0 = L[e] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem gpp_spec (τj τk : P D.n) (j k : ℕ)
    (hPj : ∀ e < D.pw, D.E.PR ((D.PWlit.getD j []).getD e 0) (τj ^ e))
    (hPk : ∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τk ^ e)) (ho : D.ordK j k ≤ D.pw) :
    ∀ pr ∈ ((D.PWlit.getD j []).take (D.ordK j k)).zip ((D.PWlit.getD k []).take (D.ordK j k)),
      ∃ e : ℕ, D.E.PR pr.1 (τj ^ e) ∧ D.E.PR pr.2 (τk ^ e) := by
  intro pr hpr
  obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.1 hpr
  rw [List.length_zip, List.length_take, List.length_take] at he
  have hepw : e < D.pw := by omega
  refine ⟨e, ?_, ?_⟩
  · rw [List.getElem_zip]
    simp only [List.getElem_take]
    have l1 : e < (D.PWlit.getD j []).length := by omega
    rw [← getD_aux _ _ l1]
    exact hPj e hepw
  · rw [List.getElem_zip]
    simp only [List.getElem_take]
    have l2 : e < (D.PWlit.getD k []).length := by omega
    rw [← getD_aux _ _ l2]
    exact hPk e hepw

theorem fx_spec (hfx : D.fxOK = true) (τj τk : P D.n) (j k : ℕ) (hj : j < D.K) (hk : k < D.K)
    (hPj : ∀ e < D.pw, D.E.PR ((D.PWlit.getD j []).getD e 0) (τj ^ e))
    (hPk : ∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τk ^ e)) :
    ∀ fp ∈ D.FXpairs j k, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < D.n) ∧
      (∀ y ∈ fp.2, y < D.n) ∧ (∀ y < D.n, (y ∈ fp.1 ↔ app (τj ^ e) y = y)) ∧
      (∀ y < D.n, (y ∈ fp.2 ↔ app (τk ^ e) y = y)) := by
  intro fp hfp
  unfold CertData.FXpairs at hfp
  obtain ⟨p, hp, hq⟩ := List.mem_filterMap.1 hfp
  obtain ⟨q, hqf, rfl⟩ := Option.map_eq_some_iff.1 hq
  have hqm := List.mem_of_find?_eq_some hqf
  have hqe : q.1 = p.1 := by
    have := List.find?_some hqf
    simpa using this
  unfold CertData.fxOK CertData.fxOKk at hfx
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hfx
  obtain ⟨⟨⟨hpe, hnd⟩, hlt⟩, hiff⟩ := hfx j hj p hp
  obtain ⟨⟨⟨hqe', hnd'⟩, hlt'⟩, hiff'⟩ := hfx k hk q hqm
  refine ⟨p.1, hnd, hnd', ?_, ?_, ?_, ?_⟩
  · intro y hy; simpa using hlt y hy
  · intro y hy; simpa using hlt' y hy
  · intro y hy
    have h1 := hiff y hy
    rw [D.E.dg_pr (hPj p.1 hpe) hy] at h1
    simpa using h1
  · intro y hy
    have h1 := hiff' y hy
    rw [hqe] at h1
    rw [D.E.dg_pr (hPk p.1 (hqe ▸ hqe')) hy] at h1
    simpa using h1

theorem setup_pair (F : GpFacts D Gp A B) (hlab : D.labInvOK = true) (hcov : D.coverOK = true)
    (hTs : D.TsOK = true) (hfx : D.fxOK = true) (j k : ℕ) (hj : j < D.K) (hk : k < D.K)
    (τj τk : P D.n) (hjc : D.E.PR (D.repC j) τj) (hkc : D.E.PR (D.repC k) τk)
    (hPj : ∀ e < D.pw, D.E.PR ((D.PWlit.getD j []).getD e 0) (τj ^ e))
    (hPk : ∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τk ^ e)) (ho : D.ordK j k ≤ D.pw) :
    Setup Gp τj τk (D.cfgK j k) :=
  mkSetup F hlab hcov hTs τj τk _ _ _ _ hjc hkc (gpp_spec τj τk j k hPj hPk ho)
    (fx_spec hfx τj τk j k hj hk hPj hPk)

theorem hA_of_classOK (k : ℕ) (h : D.classOK k = true) :
    ∀ i < D.m, ∀ t ∈ (D.cfgK k k).Ts i, D.E.dg t i ∈ D.Ai k i ∨
      (D.cfgK k k).condK i D.E.idC t = false ∨
      (D.cfgK k k).sub (D.m - 1 - i) (i + 1) t = 0 := by
  intro i hi t ht
  unfold CertData.classOK at h
  have := (List.all_eq_true.1 ((List.all_eq_true.1 h) i (List.mem_range.2 hi))) t ht
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, List.contains_eq_any_beq,
    List.any_eq_true] at this
  rcases this with (⟨q, hq, hqe⟩ | h2) | h3
  · left; rw [hqe]; exact hq
  · right; left; exact h2
  · right; right; exact h3

theorem cent_card (F : GpFacts D Gp A B) (hlab : D.labInvOK = true) (hcov : D.coverOK = true)
    (hTs : D.TsOK = true) (hfx : D.fxOK = true) (k : ℕ) (hk : k < D.K) (τ : P D.n)
    (hτG : τ ∈ Gp) (hc : D.E.PR (D.repC k) τ)
    (hP : ∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τ ^ e)) (ho : D.ordK k k ≤ D.pw)
    (hcl : D.classOK k = true) :
    Nat.card (Subgroup.centralizer ({(⟨τ, hτG⟩ : Gp)} : Set Gp)) ≤ D.Nk k := by
  classical
  have S := setup_pair F hlab hcov hTs hfx k k hk hk τ τ hc hc hP hP ho
  have hb := Cset_bound S (D.Ai k) (hA_of_classOK k hcl)
  have hb' : (Cset Gp τ 0).card ≤ D.Nk k := hb
  refine le_trans ?_ hb'
  let f : Subgroup.centralizer ({(⟨τ, hτG⟩ : Gp)} : Set Gp) → (Cset Gp τ 0 : Set (P D.n)) :=
    fun c => ⟨c.1.1, by
      rw [Finset.mem_coe, mem_Cset]
      refine ⟨c.1.2, ?_, fun j hj => absurd hj (by omega)⟩
      have := Subgroup.mem_centralizer_iff.1 c.2 ⟨τ, hτG⟩ (Set.mem_singleton _)
      exact (congrArg Subtype.val this).symm⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : a.1.1 = b.1.1 := congrArg (fun z : (Cset Gp τ 0 : Set (P D.n)) => z.1) hab
    exact Subtype.ext (Subtype.ext h1)
  have := Nat.card_le_card_of_injective f hinj
  simpa using this

theorem fcnt_eq (k : ℕ) (τ : P D.n) (e : ℕ)
    (hP : D.E.PR ((D.PWlit.getD k []).getD e 0) (τ ^ e)) :
    D.fcnt k e = ((Finset.range D.n).filter fun y => app (τ ^ e) y = y).card := by
  unfold CertData.fcnt
  have h : (List.range D.n).filter (fun y => D.E.dg ((D.PWlit.getD k []).getD e 0) y == y) =
      (List.range D.n).filter (fun y => decide (app (τ ^ e) y = y)) := by
    apply List.filter_congr
    intro y hy
    rw [List.mem_range] at hy
    rw [D.E.dg_pr hP hy, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  rw [h]
  simp [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe]

theorem not_conj_of_fcSep (hfc : D.fcOK = true) (j k : ℕ) (hj : j < D.K) (hk : k < D.K)
    (τj τk : P D.n)
    (hPj : ∀ e < D.pw, D.E.PR ((D.PWlit.getD j []).getD e 0) (τj ^ e))
    (hPk : ∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τk ^ e))
    (hs : D.fcSep j k = true) (c : P D.n) (hc : c * τj * c⁻¹ = τk) : False := by
  unfold CertData.fcSep at hs
  simp only [List.any_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hs
  obtain ⟨e, he, hne⟩ := hs
  unfold CertData.fcOK at hfc
  have hj' := (List.all_eq_true.1 ((List.all_eq_true.1 hfc) j (List.mem_range.2 hj))) e (List.mem_range.2 he)
  have hk' := (List.all_eq_true.1 ((List.all_eq_true.1 hfc) k (List.mem_range.2 hk))) e (List.mem_range.2 he)
  rw [beq_iff_eq] at hj' hk'
  rw [hj', hk', fcnt_eq j τj e (hPj e he), fcnt_eq k τk e (hPk e he)] at hne
  apply hne
  have hpow : c * τj ^ e * c⁻¹ = τk ^ e := by
    rw [← hc, conj_pow]
  have hcT : c * τj ^ e = τk ^ e * c := by
    calc c * τj ^ e = c * τj ^ e * c⁻¹ * c := by group
      _ = τk ^ e * c := by rw [hpow]
  have hcomm : ∀ y, app c (app (τj ^ e) y) = app (τk ^ e) (app c y) := by
    intro y; rw [← app_mul, ← app_mul, hcT]
  refine Finset.card_bij (fun y _ => app c y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
    refine ⟨app_lt c hy.1, ?_⟩
    rw [← hcomm, hy.2]
  · intro y1 hy1 y2 hy2 h
    have := congrArg (fun z => app c⁻¹ z) h
    simpa [app_inv_app] using this
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_range] at hz
    refine ⟨app c⁻¹ z, ?_, app_app_inv c z⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨app_lt _ hz.1, ?_⟩
    have h1 : app c (app (τj ^ e) (app c⁻¹ z)) = app c (app c⁻¹ z) := by
      rw [hcomm, app_app_inv, hz.2]
    have := congrArg (fun w => app c⁻¹ w) h1
    simpa [app_inv_app] using this

theorem not_conj (F : GpFacts D Gp A B) (hlab : D.labInvOK = true) (hcov : D.coverOK = true)
    (hTs : D.TsOK = true) (hfx : D.fxOK = true) (hfc : D.fcOK = true) (j k : ℕ) (hj : j < D.K)
    (hk : k < D.K)
    (τj τk : P D.n) (hjG : τj ∈ Gp) (hkG : τk ∈ Gp)
    (hjc : D.E.PR (D.repC j) τj) (hkc : D.E.PR (D.repC k) τk)
    (hPj : ∀ e < D.pw, D.E.PR ((D.PWlit.getD j []).getD e 0) (τj ^ e))
    (hPk : ∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τk ^ e)) (ho : D.ordK j k ≤ D.pw)
    (hp : D.pairOK j k = true) : ¬ IsConj (⟨τj, hjG⟩ : Gp) ⟨τk, hkG⟩ := by
  intro hconj
  obtain ⟨c, hc⟩ := isConj_iff.1 hconj
  have := congrArg Subtype.val hc
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
  by_cases hs : D.fcSep j k = true
  · exact not_conj_of_fcSep hfc j k hj hk τj τk hPj hPk hs c.1 this
  have hp' : (D.cfgK j k).sub D.m 0 D.E.idC = 0 := by
    unfold CertData.pairOK at hp
    simp only [Bool.not_eq_true] at hs
    simpa [hs] using hp
  have S := setup_pair F hlab hcov hTs hfx j k hj hk τj τk hjc hkc hPj hPk ho
  refine no_transporter S hp' ⟨c.1, c.2, ?_⟩
  calc c.1 * τj = c.1 * τj * c.1⁻¹ * c.1 := by group
    _ = τk * c.1 := by rw [this]

/-- `not_conj` for data without fixed-point-count separation (`FC = []`): no `fcOK` needed. -/
theorem not_conj_noFC (F : GpFacts D Gp A B) (hlab : D.labInvOK = true) (hcov : D.coverOK = true)
    (hTs : D.TsOK = true) (hfx : D.fxOK = true) (hFC : D.FC = []) (j k : ℕ) (hj : j < D.K)
    (hk : k < D.K)
    (τj τk : P D.n) (hjG : τj ∈ Gp) (hkG : τk ∈ Gp)
    (hjc : D.E.PR (D.repC j) τj) (hkc : D.E.PR (D.repC k) τk)
    (hPj : ∀ e < D.pw, D.E.PR ((D.PWlit.getD j []).getD e 0) (τj ^ e))
    (hPk : ∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τk ^ e)) (ho : D.ordK j k ≤ D.pw)
    (hp : D.pairOK j k = true) : ¬ IsConj (⟨τj, hjG⟩ : Gp) ⟨τk, hkG⟩ := by
  intro hconj
  obtain ⟨c, hc⟩ := isConj_iff.1 hconj
  have := congrArg Subtype.val hc
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
  have hs : D.fcSep j k = false := by simp [CertData.fcSep, hFC]
  have hp' : (D.cfgK j k).sub D.m 0 D.E.idC = 0 := by
    unfold CertData.pairOK at hp
    simpa [hs] using hp
  have S := setup_pair F hlab hcov hTs hfx j k hj hk τj τk hjc hkc hPj hPk ho
  refine no_transporter S hp' ⟨c.1, c.2, ?_⟩
  calc c.1 * τj = c.1 * τj * c.1⁻¹ * c.1 := by group
    _ = τk * c.1 := by rw [this]

/-- **Generic end of the pipeline.** -/
theorem ore_of_certs (F : GpFacts D Gp A B) (hlab : D.labInvOK = true)
    (hcov : D.coverOK = true) (hTs : D.TsOK = true) (hfx : D.fxOK = true) (hfc : D.fcOK = true)
    (hrep : (List.range D.K).all D.repOK = true) (hsum : D.sumOK = true)
    (hcls : ∀ k < D.K, D.classOK k = true)
    (hpair : ∀ j k, j < D.K → k < D.K → j < k → D.pairOK j k = true) :
    commutatorSet Gp = Set.univ := by
  classical
  haveI : Fintype Gp := Fintype.ofFinite _
  have hex : ∀ k : Fin D.K, ∃ τ ∈ Gp, D.E.PR (D.repC k) τ ∧
      (∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τ ^ e)) ∧ τ ≠ 1 ∧
      D.ordL.getD k 1 ≤ D.pw ∧ ∃ x ∈ Gp, ∃ y ∈ Gp, τ = x * y * x⁻¹ * y⁻¹ :=
    fun k => rep_spec F.toGenFacts hrep k k.2
  choose τ hτG hτc hτP hτne hτo hτcomm using hex
  have hord : ∀ j k : Fin D.K, D.ordK j k ≤ D.pw := fun j k => max_le (hτo j) (hτo k)
  let g : Fin D.K → Gp := fun k => ⟨τ k, hτG k⟩
  have hcard : Fintype.card Gp = D.order := by
    rw [← Nat.card_eq_fintype_card]; exact F.card
  have hsumF : Fintype.card Gp ≤ 1 + ∑ k : Fin D.K, Fintype.card Gp / D.Nk k.val := by
    rw [hcard]
    unfold CertData.sumOK at hsum
    simpa using hsum
  have hnc : ∀ j k, j ≠ k → ¬ IsConj (g j) (g k) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact not_conj F hlab hcov hTs hfx hfc j k j.2 k.2 (τ j) (τ k) (hτG j) (hτG k) (hτc j)
        (hτc k) (hτP j) (hτP k) (hord j k) (hpair j k j.2 k.2 h)
    · intro hc
      exact not_conj F hlab hcov hTs hfx hfc k j k.2 j.2 (τ k) (τ j) (hτG k) (hτG j) (hτc k)
        (hτc j) (hτP k) (hτP j) (hord k j) (hpair k j k.2 j.2 h) hc.symm
  have hcov' := class_cover_fast g (fun k => D.Nk k.val)
    (fun k h => hτne k (congrArg Subtype.val h))
    (fun k => cent_card F hlab hcov hTs hfx k k.2 (τ k) (hτG k) (hτc k) (hτP k) (hord k k)
      (hcls k k.2))
    hnc hsumF
  refine ore_of_class_cover_fast g hcov' fun k => ?_
  obtain ⟨x, hx, y, hy, h⟩ := hτcomm k
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext ?_⟩
  simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, g]
  exact h.symm

end CFSG.LeanEval.Ore.CertKitFast
