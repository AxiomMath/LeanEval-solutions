module

public import LeanEval.Ore.Sporadic.Transitive

public section

namespace CFSG.LeanEval.Ore.Sporadic

open Equiv

attribute [local instance] commutatorElement

theorem mem_of_getD_list {α : Type*} (L : List (List α)) (l : ℕ) (c : α) (h : c ∈ L.getD l []) :
    ∃ L' ∈ L, c ∈ L' := by
  by_cases hl : l < L.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] at h
    exact ⟨_, List.getElem_mem hl, h⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
    simp at h

theorem commC_eq {n : ℕ} {nd : List (ℕ × ℕ)} (G : Subgroup (Perm (Fin n)))
    (hnd : ∀ e ∈ nd, GoodE G e) (wa wb : List ℕ) :
    ∃ a ∈ G, ∃ b ∈ G, commC n nd wa wb = cd ⁅a, b⁆ := by
  obtain ⟨a, ha, a1, a2⟩ := goodE_prodN G hnd wa
  obtain ⟨b, hb, b1, b2⟩ := goodE_prodN G hnd wb
  refine ⟨a, ha, b, hb, ?_⟩
  unfold commC
  rw [a1, a2, b1, b2, commutatorElement_def, cd_mul, cd_mul, cd_mul]

theorem ore_of_trans {n k N M : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (G : Subgroup (Perm (Fin n)))
    (hcard : Nat.card G ≤ N) (hN : M * n.descFactorial (k - 1) = N)
    (a b : Perm (Fin n)) (ha : a ∈ G) (hb : b ∈ G) (D : TData)
    (h1 : D.ga = cd a) (h2 : D.gA = cd a⁻¹) (h3 : D.gb = cd b) (h4 : D.gB = cd b⁻¹)
    (hok : D.Ok n k M) : commutatorSet G = Set.univ := by
  classical
  obtain ⟨hT, hSlen, hSnd, hSc, hKc, hpats, hP⟩ := hok
  have hnd : ∀ e ∈ D.nodes n, GoodE G e := by
    apply goodE_runE
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨a, ha, h1, h2⟩
    · exact ⟨b, hb, h3, h4⟩
  have hlv : ∀ L ∈ D.lvC n, ∀ c ∈ L, GoodC G c := by
    intro L hL c hc
    simp only [TData.lvC, List.mem_map] at hL
    obtain ⟨L0, _, rfl⟩ := hL
    simp only [List.mem_map] at hc
    obtain ⟨i, _, rfl⟩ := hc
    obtain ⟨g, hg, h, _⟩ := goodE_getD G hnd i
    exact ⟨g, hg, h⟩
  have hTrans : ∀ l < k, ∀ p : Fin n, l ≤ p.val → ∃ u ∈ G, (∀ i : Fin n, i.val < l → u i = i) ∧
      ∀ q : Fin n, q.val = l → u q = p := by
    intro l hl p hlp
    obtain ⟨c, hc, hd1, hd2⟩ := hT l (List.mem_range.2 hl) p.val (List.mem_range.2 p.2) hlp
    obtain ⟨L', hL', hcL'⟩ := mem_of_getD_list _ _ _ hc
    obtain ⟨u, hu, rfl⟩ := hlv L' hL' c hcL'
    refine ⟨u, hu, fun i hi => ?_, fun q hq => ?_⟩
    · have := hd1 i.val (List.mem_range.2 hi)
      rw [digit_cd u i.val i.2] at this
      exact Fin.ext this
    · have hd2' : digit n (cd u) q.val = p.val := by rw [hq]; exact hd2
      rw [digit_cd u q.val q.2] at hd2'
      exact Fin.ext hd2'
  have hF1 := transK hkn G hTrans
  have hF1' : ∀ t : ℕ → Fin n, (∀ i < k - 1, ∀ j < k - 1, t i = t j → i = j) →
      ∃ h ∈ G, ∀ i : Fin n, i.val < k - 1 → h i = t i.val :=
    fun t ht => hF1 (k - 1) (by omega) t ht
  have hstab := card_stab (r := k - 1) (by omega) (by omega) G hF1'
  have hpos : 0 < n.descFactorial (k - 1) := Nat.descFactorial_pos.2 (by omega)
  have hSM : Nat.card (PStab G (k - 1)) ≤ M := by
    have : Nat.card (PStab G (k - 1)) * n.descFactorial (k - 1) ≤ M * n.descFactorial (k - 1) := by
      rw [hN]; exact hstab.trans hcard
    exact Nat.le_of_mul_le_mul_right this hpos
  -- the enumeration of the stabilizer
  have hSlGood : ∀ c ∈ D.Sl n k, GoodC G c := by
    apply goodC_prodC
    intro L hL c hc
    exact hlv L (List.mem_of_mem_drop hL) c hc
  have hKlGood : ∀ c ∈ D.Kl n k, GoodC G c := by
    apply goodC_prodC
    intro L hL c hc
    exact hlv L (List.mem_of_mem_drop hL) c hc
  have hSg : ∀ j : Fin M, ∃ s, s ∈ PStab G (k - 1) ∧
      cd s = (D.Sl n k)[j.val]'(by rw [hSlen]; exact j.2) := by
    intro j
    have hmem := List.getElem_mem (l := D.Sl n k) (by rw [hSlen]; exact j.2 : j.val < (D.Sl n k).length)
    obtain ⟨g', hg', hc⟩ := hSlGood _ hmem
    refine ⟨g', ⟨hg', fun i hi => ?_⟩, hc.symm⟩
    have := (hSc _ hmem).2 i.val (List.mem_range.2 hi)
    rw [hc, digit_cd g' i.val i.2] at this
    exact Fin.ext this
  choose f hfmem hfcd using hSg
  have hfinj : Function.Injective f := by
    intro x y hxy
    have : (D.Sl n k)[x.val]'(by rw [hSlen]; exact x.2) = (D.Sl n k)[y.val]'(by rw [hSlen]; exact y.2) := by
      rw [← hfcd x, ← hfcd y, hxy]
    exact Fin.ext ((hSnd.getElem_inj_iff).1 this)
  have hcover := stab_cover G hSM f hfmem hfinj
  have hM : (n ^ n) = n ^ n := rfl
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨y, hyinj, π, hπ, hlen, hlt, hπy⟩ :=
    exists_shape g.1 k (by rw [Fintype.card_fin]; exact hkn) k (by omega) le_rfl
  obtain ⟨h, hhG, hhy⟩ := hF1 k le_rfl y hyinj
  set x : Perm (Fin n) := h⁻¹ * g.1 * h with hxdef
  have hxG : x ∈ G := G.mul_mem (G.mul_mem (G.inv_mem hhG) g.2) hhG
  have hx : ∀ i : Fin n, i.val < k - 1 → (x i).val = π.getD i.val 0 := by
    intro i hi
    have hπi : i.val < π.length := by omega
    have hq : π.getD i.val 0 < n := lt_of_lt_of_le (hlt _ (getD_mem' _ _ hπi)) hkn
    have hq2 : π.getD i.val 0 < k := hlt _ (getD_mem' _ _ hπi)
    have e1 : h i = y i.val := hhy i (by omega)
    have e2 : h ⟨π.getD i.val 0, hq⟩ = y (π.getD i.val 0) := hhy ⟨_, hq⟩ hq2
    have e3 := hπy i.val hπi
    have : x i = ⟨π.getD i.val 0, hq⟩ := by
      simp only [hxdef, Perm.mul_apply]
      rw [e1, e3, ← e2]
      simp
    rw [this]
  obtain ⟨P, hPm, hPpi⟩ : ∃ P ∈ D.pats, P.pi = π := by
    have : π ∈ D.pats.map (·.pi) := by rw [hpats]; exact hπ
    obtain ⟨P, hP', hPe⟩ := List.mem_map.1 this
    exact ⟨P, hP', hPe⟩
  obtain ⟨hlenP, hP1, hP2, hP3, hP4⟩ := hP P hPm
  obtain ⟨g0, hg0, e1, e2⟩ := goodE_prodN G hnd P.g0
  have hg0x : ∀ i : Fin n, i.val < k - 1 → g0 i = x i := by
    intro i hi
    have := hP1 i.val (List.mem_range.2 (by omega))
    rw [e1, digit_cd g0 i.val i.2, hPpi, ← hx i hi] at this
    exact Fin.ext this
  have hs : g0⁻¹ * x ∈ PStab G (k - 1) := by
    refine ⟨G.mul_mem (G.inv_mem hg0) hxG, fun i hi => ?_⟩
    rw [Perm.mul_apply, ← hg0x i hi]; simp
  obtain ⟨j, hj⟩ := hcover _ hs
  have hcdj : cd (g0⁻¹ * x) = (D.Sl n k)[j.val]'(by rw [hSlen]; exact j.2) := by
    rw [← hj]; exact hfcd j
  have hdig : ∀ jj : ℕ, (hjj : jj < (D.Sl n k).length) →
      digit (n ^ n) (codeL (n ^ n) (D.Sl n k)) jj = (D.Sl n k)[jj] :=
    fun jj hjj => digit_codeL _ _ jj (fun c hc => (hSc c hc).1) hjj
  have hdigK : ∀ jj : ℕ, (hjj : jj < (D.Kl n k).length) →
      digit (n ^ n) (codeL (n ^ n) (D.Kl n k)) jj = (D.Kl n k)[jj] :=
    fun jj hjj => digit_codeL _ _ jj hKc hjj
  have hjlt : j.val < (D.Sl n k).length := by rw [hSlen]; exact j.2
  have hxcd : cd x = mulC n (prodN n (D.nodes n) P.g0).1 (digit (n ^ n) (codeL (n ^ n) (D.Sl n k)) j.val) := by
    rw [hdig _ hjlt, ← hcdj, e1, ← cd_mul]
    congr 1; simp
  -- certificate entry
  have hlz : j.val < ((List.range M).zip P.cert).length := by simp [hP3]
  obtain ⟨hr, hm, heq⟩ := hP4 (((List.range M).zip P.cert)[j.val]'hlz) (List.getElem_mem hlz)
  have hjc1 : (((List.range M).zip P.cert)[j.val]'hlz).1 = j.val := by simp
  rw [hjc1] at heq
  set r := (((List.range M).zip P.cert)[j.val]'hlz).2.1 with hrdef
  set m := (((List.range M).zip P.cert)[j.val]'hlz).2.2 with hmdef
  have hrep : P.reps.getD r (0, [], []) ∈ P.reps := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
    exact List.getElem_mem hr
  obtain ⟨hrep1, hrep2⟩ := hP2 _ hrep
  obtain ⟨a', ha', b', hb', hcomm⟩ := commC_eq G hnd (P.reps.getD r (0, [], [])).2.1
    (P.reps.getD r (0, [], [])).2.2
  obtain ⟨κ, hκ, hκc⟩ := hKlGood _ (List.getElem_mem hm)
  rw [← hdigK m hm] at hκc
  rw [hκc, hrep2, hcomm, ← hxcd, ← cd_mul, ← cd_mul] at heq
  have hκx : κ * x = ⁅a', b'⁆ * κ := cd_injective heq
  have hx2 : x = κ⁻¹ * ⁅a', b'⁆ * κ := by
    calc x = κ⁻¹ * (κ * x) := by group
      _ = κ⁻¹ * (⁅a', b'⁆ * κ) := by rw [hκx]
      _ = κ⁻¹ * ⁅a', b'⁆ * κ := by group
  have hgx : g.1 = h * x * h⁻¹ := by rw [hxdef]; group
  refine mem_commutatorSet_iff.2 ⟨⟨h * κ⁻¹ * a' * κ * h⁻¹, ?_⟩, ⟨h * κ⁻¹ * b' * κ * h⁻¹, ?_⟩, ?_⟩
  · exact G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem hhG (G.inv_mem hκ)) ha') hκ) (G.inv_mem hhG)
  · exact G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem hhG (G.inv_mem hκ)) hb') hκ) (G.inv_mem hhG)
  · apply Subtype.ext
    show ⁅h * κ⁻¹ * a' * κ * h⁻¹, h * κ⁻¹ * b' * κ * h⁻¹⁆ = g.1
    rw [hgx, hx2]
    simp only [commutatorElement_def]
    group

end CFSG.LeanEval.Ore.Sporadic
