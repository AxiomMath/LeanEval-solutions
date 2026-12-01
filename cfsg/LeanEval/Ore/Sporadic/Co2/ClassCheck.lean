module

public import LeanEval.Ore.Sporadic.Co2.Sig

/-!
# One conjugacy class: centraliser bound, commutator witness, signature
-/

public section

namespace CFSG.LeanEval.Ore.Co2M

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix

variable {D : VecData}

theorem comm_witness (hB : BaseFacts D) (wr wx wy : List ℕ)
    (h : mmL (evalWL D wy) (mmL (evalWL D wx) (evalWL D wr)) = mmL (evalWL D wx) (evalWL D wy)) :
    ∃ r : J D, RepL D (evalWL D wr) r ∧ r ∈ commutatorSet (J D) := by
  obtain ⟨r, hr⟩ := genL_evalWL hB wr
  obtain ⟨x, hx⟩ := genL_evalWL hB wx
  obtain ⟨y, hy⟩ := genL_evalWL hB wy
  have h1 := hr.mul hx
  have h2 := h1.mul hy
  have h3 := hy.mul hx
  have e : r * x * y = y * x := RepL.unique (by simpa [mul_assoc] using h2) h3 h
  refine ⟨r, hr, y, x, ?_⟩
  have : r = (y * x) * (x * y)⁻¹ := by
    have e' : r = (y * x) * y⁻¹ * x⁻¹ := by
      calc r = (r * x * y) * y⁻¹ * x⁻¹ := by group
        _ = _ := by rw [e]
    rw [e']; group
  rw [commutatorElement_def, this]
  group

theorem prod_range_map (f : ℕ → ℕ) (m : ℕ) :
    ∏ i ∈ Finset.range m, f i = ((List.range m).map f).prod := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, List.range_succ, List.map_append, List.prod_append]; simp

theorem all_mem_of_chunks {Ts : List (List (List ℕ))} (g : List ℕ → Bool) (cs : List ℕ)
    (h0 : cs.head? = some 0) (hN : cs.getLast? = some (Ts.getD 0 []).length)
    (h : chunksAll (fun i => g ((Ts.getD 0 []).getD i [])) cs = true) :
    ∀ T ∈ Ts.getD 0 [], g T = true := by
  intro T hT
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hT
  cases cs with
  | nil => simp at h0
  | cons a cs =>
    simp at h0
    subst h0
    have := chunksAll_sound _ cs 0 h
    rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at hN
    have h2 := this i (Nat.zero_le _) (by simpa using (Option.some.inj hN).symm ▸ hi)
    rw [List.getD_eq_getElem _ _ hi] at h2
    exact h2

/-- The orbit list of the first base point. -/
@[expose] def Y0of (cd : CData) : List ℕ := (cd.Ts.getD 0 []).map fun T => vm T (cd.bs.getD 0 0)

theorem Y0_nodup (hB : BaseFacts D) {cd : CData} (h : levelOK D cd 0 = true) :
    ((Y0of cd).map (toVecD D.d)).Nodup := by
  have := levelOK_vecNodup hB h
  unfold Y0of
  rw [List.map_map]
  exact this

theorem Y0_inv (hB : BaseFacts D) {cd : CData} (hlev : levelOK D cd 0 = true)
    (CF : ChainFacts D cd.bs cd.Ts 6) :
    ∀ (g : J D), ∀ y ∈ Y0of cd, ∃ y' ∈ Y0of cd, g • toVecD D.d y = toVecD D.d y' := by
  intro g y hy
  obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hT
  obtain ⟨t, ht, -, -⟩ := levelOK_entries hB hlev i hi
  rw [List.getD_eq_getElem _ _ hi] at ht
  have hL : g * t ∈ Chain.L (bvec D cd.bs) 0 := Chain.mem_L.2 fun j hj => absurd hj (by omega)
  obtain ⟨T', hT', t', ht', -, htk⟩ := CF.cover 0 (by norm_num) _ hL
  refine ⟨vm T' (cd.bs.getD 0 0), List.mem_map.2 ⟨T', hT', rfl⟩, ?_⟩
  have e1 : toVecD D.d (vm T' (cd.bs.getD 0 0)) = t' • bvec D cd.bs 0 := by
    simp only [bvec]; rw [ht'.act]
  rw [e1, htk, mul_smul]
  simp only [bvec]
  rw [ht.act]

theorem Y0_sub (hB : BaseFacts D) {cd cd' : CData} (h : levelOK D cd 0 = true)
    (h' : levelOK D cd' 0 = true) (CF' : ChainFacts D cd'.bs cd'.Ts 6)
    (hmem : cd.bs.getD 0 0 ∈ Y0of cd') :
    ∀ y ∈ Y0of cd, ∃ y' ∈ Y0of cd', toVecD D.d y = toVecD D.d y' := by
  intro y hy
  obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hT
  obtain ⟨t, ht, -, -⟩ := levelOK_entries hB h i hi
  rw [List.getD_eq_getElem _ _ hi] at ht
  obtain ⟨y', hy', e⟩ := Y0_inv hB h' CF' t _ hmem
  exact ⟨y', hy', by rw [← e, ← ht.act]⟩

theorem sig_to_std (hB : BaseFacts D) {cd cd' : CData} (h : levelOK D cd 0 = true)
    (h' : levelOK D cd' 0 = true) (CF' : ChainFacts D cd'.bs cd'.Ts 6)
    (hmem : cd.bs.getD 0 0 ∈ Y0of cd') (hlen : (Y0of cd).length = (Y0of cd').length) (s : J D) :
    sigS D (Y0of cd) s = sigS D (Y0of cd') s :=
  sigS_congr (Y0_nodup hB h) (Y0_nodup hB h') (Y0_sub hB h h' CF' hmem) hlen s

theorem class_ok (hB : BaseFacts D) {Mr : Array ℕ} {Mt : List ℕ}
    (hMt : Mt.toArray = transposeRows D.d Mr) (hMl : Mt.length = D.d)
    (hM : ∀ g : J D, (mat D g)ᵀ * rowsMatrix D.d Mr * mat D g = rowsMatrix D.d Mr)
    {cd : CData} {kd : KData} (CF : ChainFacts D cd.bs cd.Ts kd.m) (hbs : kd.m ≤ cd.bs.length)
    (hlev : ∀ k < kd.m, levelOK D cd k = true)
    (hk : ∀ k < kd.m, kLevelOK D cd kd k = true)
    (hrefs : ∀ k < kd.m, kRefAll D cd Mt kd k = true) (wx wy : List ℕ)
    (hcomm : mmL (evalWL D wy) (mmL (evalWL D wx) (evalWL D kd.rw)) =
      mmL (evalWL D wx) (evalWL D wy)) :
    ∃ r : J D, RepL D (evalWL D kd.rw) r ∧ Nat.card ↥(Subgroup.centralizer ({r} : Set (J D))) ≤
        ∏ k ∈ Finset.range kd.m, kCount cd kd k ∧ r ∈ commutatorSet (J D) ∧
      sigS D (Y0of cd) r = sigL D (Y0of cd) (evalWL D kd.rw) := by
  obtain ⟨r, hr, hrc⟩ := comm_witness hB kd.rw wx wy hcomm
  exact ⟨r, hr, centralizer_bound hB hMt hMl hM CF hbs hlev hk hrefs hr, hrc, (sigL_eq hr).symm⟩


theorem not_conj_of_root {Mr : Array ℕ} {Mt : List ℕ} (hMt : Mt.toArray = transposeRows D.d Mr)
    (hMl : Mt.length = D.d)
    (hM : ∀ g : J D, (mat D g)ᵀ * rowsMatrix D.d Mr * mat D g = rowsMatrix D.d Mr)
    {R R2 : List ℕ} {r r2 : J D} (hr : RepL D R r) (hr2 : RepL D R2 r2)
    {bs : List ℕ} {Ts : List (List (List ℕ))} {m : ℕ} (CF : ChainFacts D bs Ts m) (n f : ℕ)
    (hm : 1 ≤ m) (hbs : m ≤ bs.length)
    (h : ∀ T ∈ Ts.getD 0 [], refute D.d Mt R R2 bs Ts n m f 1 (mmL T (idL D)) (imgs bs 1 (mmL T (idL D))) = true) :
    ¬ IsConj r r2 := by
  intro hc
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  have hcr : c * r = r2 * c := by rw [← hc]; group
  have hL : c ∈ Chain.L (bvec D bs) 0 := Chain.mem_L.2 fun j hj => absurd hj (by omega)
  obtain ⟨T, hT, t, ht, -, htk⟩ := CF.cover 0 (by omega) c hL
  refine refute_sound hMt hMl hM hr hr2 CF hbs n f 1 (mmL T (idL D)) _ hm
    (imgs_length _ _ _ (by omega)) (h T hT) (1 * t) (repL_one.mul ht) ?_ c hcr ?_
  · intro j hj
    rw [imgs_getD _ _ _ hj (by omega)]
    have : j = 0 := by omega
    subst this
    simp only [bvec]
    rw [(repL_one.mul ht).act]
  · intro j hj
    have : j = 0 := by omega
    subst this
    rw [one_mul, htk]

end CFSG.LeanEval.Ore.Co2M
