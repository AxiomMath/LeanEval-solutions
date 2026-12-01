module

public import LeanEval.Ore.Sporadic.Co2.ChainCheck

/-!
# Centraliser bounds from `K`-orbit spanning trees and refutations
-/

public section

namespace CFSG.LeanEval.Ore.Co2M

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix

variable {D : VecData}

structure KData where
  rw : List ℕ
  kg : List (List (List ℕ))
  kt : List (List (ℕ × ℕ))
  kr : List (List ℕ)
  kdp : List (List ℕ)
  fuel : ℕ
  n : ℕ
  m : ℕ

@[expose] def kEntOK (D : VecData) (cd : CData) (kd : KData)
    (k : ℕ) (egs : List (List ℕ)) (Tl : List (List ℕ)) (kt : List (ℕ × ℕ)) (kr dp : List ℕ)
    (i : ℕ) : Bool :=
  let pg := kt.getD i (0, 0)
  if pg.1 = i then kr.getD i 0 == i
  else decide (pg.1 < Tl.length) && decide (dp.getD pg.1 0 < dp.getD i 0) &&
     decide (pg.2 < egs.length) &&
     vm (egs.getD pg.2 []) (vm (Tl.getD pg.1 []) (cd.bs.getD k 0)) ==
       vm (Tl.getD i []) (cd.bs.getD k 0) &&
     kr.getD i 0 == kr.getD pg.1 0

/-- The refutation at the root `i` of a `K`-orbit tree. -/
@[expose] def kRefOK (D : VecData) (cd : CData) (Mt : List ℕ) (kd : KData) (k : ℕ)
    (i : ℕ) : Bool :=
  let rE := evalWL D kd.rw
  let Tl := cd.Ts.getD k []
  if (kd.kr.getD k []).getD i 0 == i && i != 0 then
    refute D.d Mt rE rE cd.bs cd.Ts kd.n kd.m kd.fuel (k + 1) (Tl.getD i [])
      (imgs cd.bs (k + 1) (Tl.getD i []))
  else true

@[expose] def kEntI (D : VecData) (cd : CData) (kd : KData) (k : ℕ) (i : ℕ) : Bool :=
  kEntOK D cd kd k ((kd.kg.getD k []).map (evalWL D)) (cd.Ts.getD k []) (kd.kt.getD k [])
    (kd.kr.getD k []) (kd.kdp.getD k []) i

@[expose] def kLevelBase (D : VecData) (cd : CData) (kd : KData) (k : ℕ) : Bool :=
  let rE := evalWL D kd.rw
  let egs := (kd.kg.getD k []).map (evalWL D)
  let Tl := cd.Ts.getD k []
  let kt := kd.kt.getD k []
  let kr := kd.kr.getD k []
  (kt.length == Tl.length) && (kr.length == Tl.length) &&
  egs.all (fun E => (mmL rE E == mmL E rE) &&
    (List.range k).all fun j => vm E (cd.bs.getD j 0) == cd.bs.getD j 0)

@[expose] def kEntAll (D : VecData) (cd : CData) (kd : KData) (k : ℕ) : Bool :=
  (List.range (cd.Ts.getD k []).length).all (kEntI D cd kd k)

@[expose] def kLevelOK (D : VecData) (cd : CData) (kd : KData) (k : ℕ) : Bool :=
  kLevelBase D cd kd k && kEntAll D cd kd k

theorem kLevelOK_of_parts {cd : CData} {kd : KData} {k : ℕ} (h1 : kLevelBase D cd kd k = true)
    (h2 : kEntAll D cd kd k = true) : kLevelOK D cd kd k = true := by
  simp [kLevelOK, h1, h2]

@[expose] def kRefAll (D : VecData) (cd : CData) (Mt : List ℕ) (kd : KData) (k : ℕ) : Bool :=
  (List.range (cd.Ts.getD k []).length).all (kRefOK D cd Mt kd k)

/-- Check `f` on consecutive chunks `[c₀,c₁), [c₁,c₂), …`. -/
@[expose] def chunksAll (f : ℕ → Bool) : List ℕ → Bool
  | a :: b :: rest => decide (a ≤ b) && (List.range' a (b - a)).all f && chunksAll f (b :: rest)
  | _ => true

theorem chunksAll_sound (f : ℕ → Bool) :
    ∀ (cs : List ℕ) (a : ℕ), chunksAll f (a :: cs) = true →
      ∀ i, a ≤ i → i < (a :: cs).getLast (List.cons_ne_nil _ _) → f i = true := by
  intro cs
  induction cs with
  | nil => intro a _ i h1 h2; simp at h2; omega
  | cons b cs ih =>
    intro a hall i hai hib
    simp only [chunksAll, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range'_1] at hall
    obtain ⟨⟨hab, h1⟩, h2⟩ := hall
    by_cases hi : i < b
    · exact h1 i ⟨hai, by omega⟩
    · push_neg at hi
      exact ih b h2 i hi (by simpa using hib)

theorem kRefAll_of_chunks {cd : CData} {Mt : List ℕ} {kd : KData} {k : ℕ} (cs : List ℕ)
    (h0 : cs.head? = some 0) (hN : cs.getLast? = some (cd.Ts.getD k []).length)
    (h : chunksAll (kRefOK D cd Mt kd k) cs = true) : kRefAll D cd Mt kd k = true := by
  cases cs with
  | nil => simp at h0
  | cons a cs =>
    simp at h0
    subst h0
    have := chunksAll_sound (kRefOK D cd Mt kd k) cs 0 h
    unfold kRefAll
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    apply this i (Nat.zero_le _)
    rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at hN
    simpa using (Option.some.inj hN).symm ▸ hi

theorem kEntAll_of_chunks {cd : CData} {kd : KData} {k : ℕ} (cs : List ℕ)
    (h0 : cs.head? = some 0) (hN : cs.getLast? = some (cd.Ts.getD k []).length)
    (h : chunksAll (kEntI D cd kd k) cs = true) : kEntAll D cd kd k = true := by
  cases cs with
  | nil => simp at h0
  | cons a cs =>
    simp at h0
    subst h0
    have := chunksAll_sound (kEntI D cd kd k) cs 0 h
    unfold kEntAll
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    apply this i (Nat.zero_le _)
    rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at hN
    simpa using (Option.some.inj hN).symm ▸ hi

/-- Size of the main `K`-orbit at level `k`. -/
@[expose] def kCount (cd : CData) (kd : KData) (k : ℕ) : ℕ :=
  ((List.range (cd.Ts.getD k []).length).filter fun i => (kd.kr.getD k []).getD i 0 == 0).length

theorem kLevelOK_parts {cd : CData} {kd : KData} {k : ℕ}
    (h : kLevelOK D cd kd k = true) :
    ((kd.kt.getD k []).length = (cd.Ts.getD k []).length ∧
      (kd.kr.getD k []).length = (cd.Ts.getD k []).length) ∧
    (∀ E ∈ (kd.kg.getD k []).map (evalWL D),
      mmL (evalWL D kd.rw) E = mmL E (evalWL D kd.rw) ∧
        ∀ j < k, vm E (cd.bs.getD j 0) = cd.bs.getD j 0) ∧
    (∀ i < (cd.Ts.getD k []).length,
      kEntOK D cd kd k ((kd.kg.getD k []).map (evalWL D)) (cd.Ts.getD k [])
        (kd.kt.getD k []) (kd.kr.getD k []) (kd.kdp.getD k []) i = true) := by
  unfold kLevelOK kLevelBase kEntAll kEntI at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨h1, h2⟩, h3, h4⟩


theorem gamma_mem (hB : BaseFacts D) {cd : CData} {kd : KData} {k : ℕ} {r : J D}
    (hr : RepL D (evalWL D kd.rw) r)
    (hE : ∀ E ∈ (kd.kg.getD k []).map (evalWL D),
      mmL (evalWL D kd.rw) E = mmL E (evalWL D kd.rw) ∧
        ∀ j < k, vm E (cd.bs.getD j 0) = cd.bs.getD j 0) :
    ∀ E ∈ (kd.kg.getD k []).map (evalWL D), ∃ γ : J D, RepL D E γ ∧
      γ ∈ Subgroup.centralizer {r} ∧ γ ∈ Chain.L (bvec D cd.bs) k := by
  intro E hEm
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hEm
  obtain ⟨γ, hγ⟩ := genL_evalWL hB w
  obtain ⟨hcomm, hfix⟩ := hE _ hEm
  refine ⟨γ, hγ, ?_, Chain.mem_L.2 fun j hj => ?_⟩
  · rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    exact (RepL.unique (hγ.mul hr) (hr.mul hγ) hcomm).symm
  · simp only [bvec]
    rw [hγ.act, hfix j hj]

theorem tree_lemma (hB : BaseFacts D) {cd : CData} {kd : KData} {k : ℕ} {r : J D}
    (hr : RepL D (evalWL D kd.rw) r) (hk : kLevelOK D cd kd k = true) :
    ∀ i < (cd.Ts.getD k []).length, (kd.kr.getD k []).getD i 0 < (cd.Ts.getD k []).length ∧
      (kd.kr.getD k []).getD ((kd.kr.getD k []).getD i 0) 0 = (kd.kr.getD k []).getD i 0 ∧
      ∃ κ : J D, κ ∈ Subgroup.centralizer {r} ∧
      κ ∈ Chain.L (bvec D cd.bs) k ∧
      κ • toVecD D.d (vm ((cd.Ts.getD k []).getD ((kd.kr.getD k []).getD i 0) []) (cd.bs.getD k 0)) =
        toVecD D.d (vm ((cd.Ts.getD k []).getD i []) (cd.bs.getD k 0)) := by
  obtain ⟨-, hE, hEnt⟩ := kLevelOK_parts hk
  have hγ := gamma_mem hB hr hE
  have key : ∀ n : ℕ, ∀ i, (kd.kdp.getD k []).getD i 0 = n → i < (cd.Ts.getD k []).length →
      (kd.kr.getD k []).getD i 0 < (cd.Ts.getD k []).length ∧
      (kd.kr.getD k []).getD ((kd.kr.getD k []).getD i 0) 0 = (kd.kr.getD k []).getD i 0 ∧
      ∃ κ : J D, κ ∈ Subgroup.centralizer {r} ∧
      κ ∈ Chain.L (bvec D cd.bs) k ∧
      κ • toVecD D.d (vm ((cd.Ts.getD k []).getD ((kd.kr.getD k []).getD i 0) []) (cd.bs.getD k 0)) =
        toVecD D.d (vm ((cd.Ts.getD k []).getD i []) (cd.bs.getD k 0)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hdi hi
      have h := hEnt i hi
      unfold kEntOK at h
      by_cases hp : ((kd.kt.getD k []).getD i (0, 0)).1 = i
      · rw [if_pos hp] at h
        have : (kd.kr.getD k []).getD i 0 = i := by simpa using h
        rw [this]
        exact ⟨hi, by rw [this], 1, Subgroup.one_mem _, Subgroup.one_mem _, one_smul _ _⟩
      · rw [if_neg hp] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨hplt, hdp⟩, hg⟩, hmul⟩, hroot⟩ := h
        obtain ⟨hrlt, hrid, κ', hκc, hκL, hκ⟩ :=
          ih _ (by omega) _ rfl hplt
        have hmem : ((kd.kg.getD k []).map (evalWL D)).getD
            (((kd.kt.getD k []).getD i (0, 0)).2) [] ∈ (kd.kg.getD k []).map (evalWL D) := by
          have hg' : ((kd.kt.getD k []).getD i (0, 0)).2 <
              ((kd.kg.getD k []).map (evalWL D)).length := by simpa using hg
          rw [List.getD_eq_getElem _ _ hg']
          exact List.getElem_mem hg'
        obtain ⟨γ, hγE, hγc, hγL⟩ := hγ _ hmem
        rw [hroot]
        refine ⟨hrlt, hrid, γ * κ', Subgroup.mul_mem _ hγc hκc, Subgroup.mul_mem _ hγL hκL, ?_⟩
        rw [mul_smul, hκ, hγE.act, hmul]
  intro i hi
  exact key _ i rfl hi

open Classical in
theorem centralizer_bound (hB : BaseFacts D) {Mr : Array ℕ} {Mt : List ℕ} (hMt : Mt.toArray = transposeRows D.d Mr)
    (hMl : Mt.length = D.d)
    (hM : ∀ g : J D, (mat D g)ᵀ * rowsMatrix D.d Mr * mat D g = rowsMatrix D.d Mr)
    {cd : CData} {kd : KData} (CF : ChainFacts D cd.bs cd.Ts kd.m) (hbs : kd.m ≤ cd.bs.length)
    (hlev : ∀ k < kd.m, levelOK D cd k = true)
    (hk : ∀ k < kd.m, kLevelOK D cd kd k = true)
    (hrefs : ∀ k < kd.m, kRefAll D cd Mt kd k = true) {r : J D}
    (hr : RepL D (evalWL D kd.rw) r) :
    Nat.card ↥(Subgroup.centralizer ({r} : Set (J D))) ≤ ∏ k ∈ Finset.range kd.m, kCount cd kd k := by
  set S : ℕ → Finset (Fin D.d → ZMod 2) := fun k =>
    (((List.range (cd.Ts.getD k []).length).filter fun i => (kd.kr.getD k []).getD i 0 == 0).map
      fun i => toVecD D.d (vm ((cd.Ts.getD k []).getD i []) (cd.bs.getD k 0))).toFinset
    with hSdef
  have hS : ∀ k < kd.m, ∀ g ∈ Subgroup.centralizer ({r} : Set (J D)) ⊓ Chain.L (bvec D cd.bs) k,
      g • bvec D cd.bs k ∈ S k := by
    intro k hk6 g hg
    obtain ⟨hgC, hgL⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨T, hT, t, ht, htL, htk⟩ := CF.cover k hk6 g hgL
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hT
    have hTi : (cd.Ts.getD k [])[i] = (cd.Ts.getD k []).getD i [] := by
      rw [List.getD_eq_getElem _ _ hi]
    rw [hTi] at ht
    have hy : g • bvec D cd.bs k = toVecD D.d (vm ((cd.Ts.getD k []).getD i []) (cd.bs.getD k 0)) := by
      rw [← htk]; simp only [bvec]; rw [ht.act]
    rw [hy]
    simp only [hSdef, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
    refine ⟨i, ⟨hi, ?_⟩, rfl⟩
    by_contra hroot
    obtain ⟨hρlt, hρid, κ, hκC, hκL, hκ⟩ := tree_lemma hB hr (hk k hk6) i hi
    set ρ := (kd.kr.getD k []).getD i 0 with hρ
    obtain ⟨tρ, htρ, hfixρ, -⟩ := levelOK_entries hB (hlev k hk6) ρ hρlt
    -- the refutation at the root ρ
    have hentρ : kRefOK D cd Mt kd k ρ = true :=
      (List.all_eq_true.1 (hrefs k hk6)) ρ (List.mem_range.2 hρlt)
    have href : refute D.d Mt (evalWL D kd.rw) (evalWL D kd.rw) cd.bs cd.Ts kd.n kd.m
        kd.fuel (k + 1) ((cd.Ts.getD k []).getD ρ []) (imgs cd.bs (k + 1) ((cd.Ts.getD k []).getD ρ [])) = true := by
      have hρne : (ρ != 0) = true := by simpa using hroot
      unfold kRefOK at hentρ
      simp only [hρid, hρne, beq_self_eq_true, Bool.and_self, if_true] at hentρ
      exact hentρ
    refine refute_sound hMt hMl hM hr hr CF hbs kd.n kd.fuel (k + 1) _ _ (by omega)
      (imgs_length _ _ _ (by omega)) href tρ htρ ?_ (κ⁻¹ * g) ?_ ?_
    · intro j hj
      rw [imgs_getD _ _ _ hj (by omega)]
      simp only [bvec]
      rw [htρ.act]
    · have hκC' : κ⁻¹ ∈ Subgroup.centralizer ({r} : Set (J D)) := Subgroup.inv_mem _ hκC
      have := Subgroup.mul_mem _ hκC' hgC
      rw [Subgroup.mem_centralizer_iff] at this
      exact (this r rfl).symm
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · have h1 : κ⁻¹ * g ∈ Chain.L (bvec D cd.bs) k := Subgroup.mul_mem _ (Subgroup.inv_mem _ hκL) hgL
        rw [Chain.mem_L.1 h1 j hj']
        simp only [bvec]
        rw [htρ.act, hfixρ j hj']
      · rw [mul_smul, hy, ← hκ]
        simp only [bvec]
        rw [htρ.act, inv_smul_smul]
  have hbase : ∀ g ∈ Subgroup.centralizer ({r} : Set (J D)) ⊓ Chain.L (bvec D cd.bs) kd.m, g = 1 :=
    fun g hg => CF.base g (Subgroup.mem_inf.1 hg).2
  have h6 : Nat.card ↥(Subgroup.centralizer ({r} : Set (J D)) ⊓ Chain.L (bvec D cd.bs) kd.m) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨1, Subgroup.one_mem _⟩⟩
    rw [hbase x.1 x.2, hbase y.1 y.2]
  have := Chain.card_le_prod (bvec D cd.bs) (Subgroup.centralizer ({r} : Set (J D))) S kd.m hS kd.m 0 (zero_add _)
  rw [Chain.L_zero, inf_top_eq, h6, one_mul] at this
  refine this.trans ?_
  rw [← Finset.range_eq_Ico]
  apply Finset.prod_le_prod' 
  intro k hk6
  simp only [hSdef]
  refine (List.toFinset_card_le _).trans ?_
  simp [kCount]


theorem formInv (hB : BaseFacts D) {Mr : Array ℕ}
    (hA : mulRows D.d (mulRows D.d D.colsA Mr) D.rowsA = Mr)
    (hBB : mulRows D.d (mulRows D.d D.colsB Mr) D.rowsB = Mr) :
    ∀ g : J D, (mat D g)ᵀ * rowsMatrix D.d Mr * mat D g = rowsMatrix D.d Mr := by
  intro g
  have key : ∀ x : GL (Fin D.d) (ZMod 2), x ∈ J D →
      ((x : Matrix (Fin D.d) (Fin D.d) (ZMod 2)))ᵀ * rowsMatrix D.d Mr *
        (x : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) = rowsMatrix D.d Mr := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · have e : ((gA D : GL (Fin D.d) (ZMod 2)) : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) = mA D := a_val hB
        rw [e, ← rowsMatrix_rowsA, ← rowsMatrix_transposeRows]
        have := congrArg (rowsMatrix D.d) hA
        rw [rowsMatrix_mulRows, rowsMatrix_mulRows] at this
        exact this
      · have e : ((gB D : GL (Fin D.d) (ZMod 2)) : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) = mB D := b_val hB
        rw [e, ← rowsMatrix_rowsB, ← rowsMatrix_transposeRows]
        have := congrArg (rowsMatrix D.d) hBB
        rw [rowsMatrix_mulRows, rowsMatrix_mulRows] at this
        exact this
    | one => simp
    | mul x y _ _ hx hy =>
      simp only [Units.val_mul, Matrix.transpose_mul]
      calc _ = (y : Matrix _ _ _)ᵀ * ((x : Matrix _ _ _)ᵀ * rowsMatrix D.d Mr * (x : Matrix _ _ _)) *
            (y : Matrix _ _ _) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hx, hy]
    | inv x _ hx =>
      have hu : (x : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) * ((x⁻¹ : GL (Fin D.d) (ZMod 2)) : Matrix _ _ _) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc ((x⁻¹ : GL (Fin D.d) (ZMod 2)) : Matrix _ _ _)ᵀ * rowsMatrix D.d Mr *
            ((x⁻¹ : GL (Fin D.d) (ZMod 2)) : Matrix _ _ _)
          = ((x⁻¹ : GL (Fin D.d) (ZMod 2)) : Matrix _ _ _)ᵀ *
            ((x : Matrix _ _ _)ᵀ * rowsMatrix D.d Mr * (x : Matrix _ _ _)) *
            ((x⁻¹ : GL (Fin D.d) (ZMod 2)) : Matrix _ _ _) := by rw [hx]
        _ = ((x * x⁻¹ : GL (Fin D.d) (ZMod 2)) : Matrix _ _ _)ᵀ * rowsMatrix D.d Mr *
            ((x * x⁻¹ : GL (Fin D.d) (ZMod 2)) : Matrix _ _ _) := by
              simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = _ := by simp
  exact key g g.2

end CFSG.LeanEval.Ore.Co2M
