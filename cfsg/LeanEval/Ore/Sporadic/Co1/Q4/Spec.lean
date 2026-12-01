module

public import LeanEval.Ore.Sporadic.Co1.Q4.Form

/-!
# The centraliser bound with the refined vector type `typ4`

Copy of `TabCo1.candList / lvlOK / boundOK / card_le_of_boundOK / card_inf_GA_le_of_powBound` with
`typN` replaced by `typ4N` (types `3` and `4` separated by the invariant quadratic form).
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native CFSG.Sporadic.Co1Schreier
  CFSG.Sporadic.Co1Block CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co1F Matrix
  CFSG.HardMathSupport.Dickson.I271.TabCo1

@[expose] noncomputable def candList4 (xs : Std.HashSet Nat) (cs : Array (Array Nat)) (base : List Nat)
    (u : Nat) (conds : List Cond) : List Nat :=
  conds.foldl (fun cand c =>
    cand.filter fun x =>
      typ4N xs (combN cs c.1 (fN cs base c.2) x) == typ4N xs (combN cs c.1 (fN cs base c.2) u))
    certVecs.toList

@[expose] noncomputable def lvlOK4 (xs : Std.HashSet Nat) (cs : Array (Array Nat)) (base : List Nat)
    (i : Nat) (conds : List Cond) (cnt : Nat) : Bool :=
  xs.contains (base.getD i 0) &&
    decide ((candList4 xs cs (base.take i) (base.getD i 0) conds).length ≤ cnt)

@[expose] noncomputable def boundOK4 (cs : Array (Array Nat)) (nb : Nat) (base : List Nat)
    (conds : List (List Cond)) (cnts : List Nat) (span : List (Nat × Nat))
    (comb : List Nat) : Bool :=
  let xs := xsSet ()
  decide (cs.size = nb) && decide (conds.length = base.length) &&
    decide (cnts.length = base.length) &&
    (List.range base.length).all (fun i => lvlOK4 xs cs base i (conds.getD i []) (cnts.getD i 0)) &&
    spanOK cs nb base span comb

section Orbit

variable
  {cs : Array (Array ℕ)} {B : ℕ → Matrix (Fin 24) (Fin 24) (ZMod 2)}
  {H : Subgroup GL24} {base : List ℕ}

theorem mem_candList4 (xs : Std.HashSet ℕ) (cs : Array (Array ℕ)) (base : List ℕ) (u : ℕ)
    (conds : List Cond) (x : ℕ) :
    x ∈ candList4 xs cs base u conds ↔ x ∈ certVecs.toList ∧ ∀ c ∈ conds,
      typ4N xs (combN cs c.1 (fN cs base c.2) x) = typ4N xs (combN cs c.1 (fN cs base c.2) u) := by
  unfold candList4
  rw [mem_foldl_filter (fun c x => typ4N xs (combN cs c.1 (fN cs base c.2) x) ==
      typ4N xs (combN cs c.1 (fN cs base c.2) u)) conds certVecs.toList x]
  simp only [beq_iff_eq]

theorem mem_candList4_of_mem_vCh (hHA : H ≤ GA)
    (hB : ∀ a v, B a *ᵥ toVecD 24 v = toVecD 24 (vecMulN 24 (cs.getD a #[]) v))
    (hlt : ∀ (a j : ℕ), (cs.getD a #[])[j]?.getD 0 < 2 ^ 24)
    (hcomm : ∀ g ∈ H, ∀ a, ((g : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) * B a =
      B a * ((g : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)))
    {i : ℕ} {g : GL24} (hg : g ∈ vCh H base i) (u y : ℕ) (hy : y ∈ certVecs.toList)
    (hyu : toVecD 24 y = ((g : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ toVecD 24 u)
    (conds : List Cond) : y ∈ candList4 (xsSet ()) cs (base.take i) u conds := by
  rw [mem_candList4]
  refine ⟨hy, fun c _ => ?_⟩
  have hgH : g ∈ H := vCh_le i hg
  have hM := hcomm g hgH
  have hF : ((g : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ
      toVecD 24 (fN cs (base.take i) c.2) = toVecD 24 (fN cs (base.take i) c.2) := by
    refine fN_fixed hB hM _ _ (fun s _ => ?_)
    rw [getD_take_zero]
    by_cases h : s.1 < i
    · rw [if_pos h]
      exact fix_of_mem_vCh hg h
    · rw [if_neg h, toVecD_zero, Matrix.mulVec_zero]
  have hF' := fN_lt hlt (base.take i) c.2
  have h1 := combN_equiv hB hM c.1 hF hyu
  rw [typ4N_eq (combN_lt hlt c.1 hF' y), typ4N_eq (combN_lt hlt c.1 hF' u), h1]
  exact typ4V_mulVec (hHA hgH) _

theorem card_orbit_le_candList4 (hHA : H ≤ GA)
    (hB : ∀ a v, B a *ᵥ toVecD 24 v = toVecD 24 (vecMulN 24 (cs.getD a #[]) v))
    (hlt : ∀ (a j : ℕ), (cs.getD a #[])[j]?.getD 0 < 2 ^ 24)
    (hcomm : ∀ g ∈ H, ∀ a, ((g : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) * B a =
      B a * ((g : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)))
    (i : ℕ) (hu : base.getD i 0 ∈ certVecs.toList) (conds : List Cond) :
    Nat.card (MulAction.orbit (vCh H base i) (toVecD 24 (base.getD i 0))) ≤
      (candList4 (xsSet ()) cs (base.take i) (base.getD i 0) conds).length := by
  set Lc := candList4 (xsSet ()) cs (base.take i) (base.getD i 0) conds with hLc
  have hsub : (MulAction.orbit (vCh H base i) (toVecD 24 (base.getD i 0)) : Set Vec24) ⊆
      toVecD 24 '' ((Lc.toFinset : Finset ℕ) : Set ℕ) := by
    intro w hw
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hw
    have hgw : g • toVecD 24 (base.getD i 0) =
        ((g : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ toVecD 24 (base.getD i 0) := by
      rw [Subgroup.smul_def, vecAct_smul]
    obtain ⟨y, hy, hyw⟩ := exists_mem_of_certX
      (mulVec_mem_certX (hHA (vCh_le i g.2)) (toVecD_mem_certX hu))
    refine ⟨y, ?_, by rw [hyw, hgw]⟩
    simp only [Finset.mem_coe, List.mem_toFinset]
    exact mem_candList4_of_mem_vCh hHA hB hlt hcomm g.2 _ y hy hyw conds
  calc Nat.card (MulAction.orbit (vCh H base i) (toVecD 24 (base.getD i 0)))
      = Set.ncard (MulAction.orbit (vCh H base i) (toVecD 24 (base.getD i 0)) : Set Vec24) :=
        Nat.card_coe_set_eq _
    _ ≤ Set.ncard (toVecD 24 '' ((Lc.toFinset : Finset ℕ) : Set ℕ)) :=
        Set.ncard_le_ncard hsub ((Finset.finite_toSet _).image _)
    _ ≤ Set.ncard (((Lc.toFinset : Finset ℕ)) : Set ℕ) :=
        Set.ncard_image_le (Finset.finite_toSet _)
    _ = Lc.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Lc.length := List.toFinset_card_le _

theorem boundOK4_spec {nb : ℕ} {conds : List (List Cond)} {cnts : List ℕ} {span : List (ℕ × ℕ)}
    {comb : List ℕ} (h : boundOK4 cs nb base conds cnts span comb = true) :
    cs.size = nb ∧ conds.length = base.length ∧ cnts.length = base.length ∧
      (∀ i < base.length, base.getD i 0 ∈ certVecs.toList ∧
        (candList4 (xsSet ()) cs (base.take i) (base.getD i 0) (conds.getD i [])).length ≤
          cnts.getD i 0) ∧ spanOK cs nb base span comb = true := by
  unfold boundOK4 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, fun i hi => ?_, h5⟩
  have := h4 i hi
  unfold lvlOK4 at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨contains_xs.1 this.1, this.2⟩

theorem card_le_of_boundOK4 (hHA : H ≤ GA) {nb : ℕ} {β : ℕ → GL24}
    (hcs : ∀ a < nb, ActsBy (β a) (cs.getD a #[]))
    (hcl : ∀ (a j : ℕ), (cs.getD a #[])[j]?.getD 0 < 2 ^ 24)
    (hcomm : ∀ g ∈ H, ∀ a < nb, g * β a = β a * g)
    {conds : List (List Cond)} {cnts : List ℕ} {span : List (ℕ × ℕ)} {comb : List ℕ}
    (h : boundOK4 cs nb base conds cnts span comb = true) : Nat.card H ≤ cnts.prod := by
  obtain ⟨hsz, -, hcnt, hlev, hspanOK⟩ := boundOK4_spec h
  obtain ⟨hs24, -, hspj, hspan⟩ := spanOK_spec hspanOK
  let B : ℕ → Matrix (Fin 24) (Fin 24) (ZMod 2) :=
    fun a => if a < nb then ((β a : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) else 0
  have hB : ∀ a v, B a *ᵥ toVecD 24 v = toVecD 24 (vecMulN 24 (cs.getD a #[]) v) := by
    intro a v
    by_cases ha : a < nb
    · simp only [B, if_pos ha]
      exact hcs a ha v
    · simp only [B, if_neg ha]
      rw [cs_getD_of_le hsz (by omega), toVecD_vecMulN_empty, Matrix.zero_mulVec]
  have hcB : ∀ g ∈ H, ∀ a, ((g : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) * B a =
      B a * ((g : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) := by
    intro g hg a
    by_cases ha : a < nb
    · simp only [B, if_pos ha]
      rw [← Units.val_mul, ← Units.val_mul, hcomm g hg a ha]
    · simp only [B, if_neg ha, Matrix.mul_zero, Matrix.zero_mul]
  have key := card_le_prod_of_orbit_bound (H := H) (base := base) (fun i => cnts.getD i 0)
    (fun i hi => le_trans (card_orbit_le_candList4 hHA hB hcl hcB i (hlev i hi).1 (conds.getD i []))
      (hlev i hi).2)
    (fun g hg => eq_one_of_fix_span hB (hcB g (vCh_le _ hg))
      (fun j hj => fix_of_mem_vCh hg hj) hs24 (fun s hs => (hspj s hs).1) hspan)
  rwa [← hcnt, prod_range_getD] at key

theorem card_le_of_listBound4 {rs : List Native.Rows} {βs : List GL24} (hr : List.Forall₂ MRep rs βs)
    {H : Subgroup GL24} (hHA : H ≤ GA) (hcomm : ∀ g ∈ H, ∀ β ∈ βs, g * β = β * g) {nb : ℕ}
    (hnb : rs.length = nb) {base : List ℕ} {conds : List (List Cond)} {cnts : List ℕ}
    {span : List (ℕ × ℕ)} {comb : List ℕ}
    (h : boundOK4 (colsOf rs) nb base conds cnts span comb = true) : Nat.card H ≤ cnts.prod := by
  subst hnb
  have hlen : rs.length = βs.length := hr.length_eq
  refine card_le_of_boundOK4 (β := fun a => βs.getD a 1) hHA ?_ ?_ ?_ h
  · intro a ha
    rw [colsOf_getD ha]
    exact (getD_rep hr MRep.one a).actsBy
  · intro a j
    by_cases ha : a < rs.length
    · rw [colsOf_getD ha]
      exact CFSG.Sporadic.Co1.Module.transposeRows_lt _ j
    · rw [colsOf_getD_of_le (not_lt.1 ha)]
      simp
  · intro g hg a ha
    refine hcomm g hg _ ?_
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _

theorem card_inf_GA_le_of_powBound4 {k : GL24} {kR : Native.Rows} (rk : MRep kR k) (n : ℕ)
    {base : List ℕ} {conds : List (List Cond)} {cnts : List ℕ} {span : List (ℕ × ℕ)}
    {comb : List ℕ}
    (h : boundOK4 (colsOf (powList kR n)) n base conds cnts span comb = true) :
    Nat.card ↥(Subgroup.centralizer ({k} : Set GL24) ⊓ GA) ≤ cnts.prod := by
  have hr : List.Forall₂ MRep (powList kR n) ((List.range n).map fun a => k ^ a) := by
    unfold powList
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun a _ => ?_
    exact rk.pow a
  have hlen : (powList kR n).length = n := by simp [powList]
  have hcomm : ∀ g ∈ Subgroup.centralizer ({k} : Set GL24) ⊓ GA,
      ∀ β ∈ (List.range n).map (fun a => k ^ a), g * β = β * g := by
    intro g hg β hβ
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hβ
    have h0 := (Subgroup.mem_inf.1 hg).1
    have h1 := Subgroup.mem_centralizer_singleton_iff.1 h0
    exact comm_pow_aux h1 a
  exact card_le_of_listBound4 hr inf_le_right hcomm hlen h

end Orbit

end CFSG.LeanEval.Ore.Co1S
