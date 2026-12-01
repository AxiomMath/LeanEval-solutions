module

public import LeanEval.Ore.Sporadic.Co2.KTree

/-!
# Conjugacy invariants: fixed-point counts of powers on the orbit `Δ`
-/

public section

namespace CFSG.LeanEval.Ore.Co2M

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix

variable {D : VecData}

theorem zeroD_iff {d x : ℕ} : zeroD d x = true ↔ toVecD d x = 0 := by
  constructor
  · exact zeroD_sound
  · intro h
    simp only [zeroD, List.all_eq_true, List.mem_range, Bool.not_eq_true']
    intro j hj
    have := congrFun h ⟨j, hj⟩
    rw [toVecD_apply] at this
    by_contra hx
    simp only [Bool.not_eq_false] at hx
    rw [if_pos hx] at this
    exact one_ne_zero this

theorem vec_add_eq_zero {d : ℕ} {u v : Fin d → ZMod 2} : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    funext j
    have := congrFun h j
    simp only [Pi.add_apply, Pi.zero_apply] at this
    revert this
    generalize u j = a
    generalize v j = b
    revert a b
    decide
  · rintro rfl
    funext j
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize u j = a
    revert a
    decide

/-- powers of a column list -/
@[expose] def powL (D : VecData) (E : List ℕ) : ℕ → List ℕ
  | 0 => idL D
  | e + 1 => mmL (powL D E e) E

theorem repL_powL {E : List ℕ} {r : J D} (hr : RepL D E r) (e : ℕ) : RepL D (powL D E e) (r ^ e) := by
  induction e with
  | zero => simpa [powL] using repL_one
  | succ e ih =>
    rw [pow_succ']
    exact hr.mul ih

/-- Number of points of the list fixed by the matrix. -/
@[expose] def fixCount (d : ℕ) (Y0 : List ℕ) (E : List ℕ) : ℕ :=
  (Y0.filter fun y => zeroD d (vm E y ^^^ y)).length

@[expose] def sigL (D : VecData) (Y0 : List ℕ) (E : List ℕ) : List ℕ :=
  (List.range 30).map fun e => fixCount D.d Y0 (powL D E (e + 1))

open Classical in
/-- Semantic signature. -/
noncomputable def sigS (D : VecData) (Y0 : List ℕ) (s : J D) : List ℕ :=
  (List.range 30).map fun e =>
    (Y0.filter fun y => decide ((s ^ (e + 1)) • toVecD D.d y = toVecD D.d y)).length

theorem sigL_eq {Y0 E : List ℕ} {r : J D} (hr : RepL D E r) : sigL D Y0 E = sigS D Y0 r := by
  classical
  unfold sigL sigS
  refine List.map_congr_left fun e _ => ?_
  unfold fixCount
  congr 1
  refine List.filter_congr fun y _ => ?_
  have h := (repL_powL hr (e + 1)).act y
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  rw [h, zeroD_iff, toVecD_xor, vec_add_eq_zero]


open Classical in
theorem fix_card_conj (N : Finset (Fin D.d → ZMod 2)) (hN : ∀ (g : J D), ∀ v ∈ N, g • v ∈ N)
    (r h : J D) (n : ℕ) :
    (N.filter (fun v => (h * r * h⁻¹) ^ n • v = v)).card = (N.filter (fun v => r ^ n • v = v)).card := by
  have hc : (h * r * h⁻¹) ^ n = h * r ^ n * h⁻¹ := conj_pow
  apply Finset.card_bij (fun v _ => h⁻¹ • v)
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨hN _ _ hv.1, ?_⟩
    have := hv.2
    rw [hc, mul_smul, mul_smul] at this
    have := congrArg (fun x => h⁻¹ • x) this
    simpa [inv_smul_smul] using this
  · intro a _ b _ e
    simpa using e
  · intro w hw
    rw [Finset.mem_filter] at hw
    refine ⟨h • w, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨hN _ _ hw.1, ?_⟩
    rw [hc, mul_smul, mul_smul, inv_smul_smul, hw.2]

open Classical in
theorem filter_len_eq_card {Y0 : List ℕ} (hnd : (Y0.map (toVecD D.d)).Nodup)
    (P : (Fin D.d → ZMod 2) → Prop) [DecidablePred P] :
    (Y0.filter fun y => decide (P (toVecD D.d y))).length =
      (((Y0.map (toVecD D.d)).toFinset).filter P).card := by
  have hfil : (Y0.map (toVecD D.d)).filter (fun v => decide (P v)) =
      (Y0.filter fun y => decide (P (toVecD D.d y))).map (toVecD D.d) := by
    rw [List.filter_map]; rfl
  have hfinset : ((Y0.map (toVecD D.d)).toFinset).filter P =
      ((Y0.map (toVecD D.d)).filter (fun v => decide (P v))).toFinset := by
    ext v
    simp [List.mem_filter]
  rw [hfinset, List.toFinset_card_of_nodup (hnd.filter _), hfil, List.length_map]

open Classical in
theorem sigS_congr {Y1 Y2 : List ℕ} (h1 : (Y1.map (toVecD D.d)).Nodup)
    (h2 : (Y2.map (toVecD D.d)).Nodup) (hsub : ∀ y ∈ Y1, ∃ y' ∈ Y2, toVecD D.d y = toVecD D.d y')
    (hlen : Y1.length = Y2.length) (s : J D) : sigS D Y1 s = sigS D Y2 s := by
  have hN : (Y1.map (toVecD D.d)).toFinset = (Y2.map (toVecD D.d)).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [List.mem_toFinset, List.mem_map] at hv ⊢
      obtain ⟨y, hy, rfl⟩ := hv
      obtain ⟨y', hy', e⟩ := hsub y hy
      exact ⟨y', hy', e.symm⟩
    · rw [List.toFinset_card_of_nodup h1, List.toFinset_card_of_nodup h2, List.length_map,
        List.length_map, hlen]
  unfold sigS
  refine List.map_congr_left fun e _ => ?_
  refine (filter_len_eq_card h1 (fun v => s ^ (e + 1) • v = v)).trans ?_
  refine Eq.trans ?_ (filter_len_eq_card h2 (fun v => s ^ (e + 1) • v = v)).symm
  rw [hN]

open Classical in
theorem sigS_conj {Y0 : List ℕ} (hnd : (Y0.map (toVecD D.d)).Nodup)
    (hinv : ∀ (g : J D), ∀ y ∈ Y0, ∃ y' ∈ Y0, g • toVecD D.d y = toVecD D.d y')
    {r s : J D} (hrs : IsConj r s) : sigS D Y0 r = sigS D Y0 s := by
  obtain ⟨h, hh⟩ := isConj_iff.1 hrs
  subst hh
  unfold sigS
  refine List.map_congr_left fun e _ => ?_
  set N : Finset (Fin D.d → ZMod 2) := (Y0.map (toVecD D.d)).toFinset with hN
  have key : ∀ (P : (Fin D.d → ZMod 2) → Prop) [DecidablePred P],
      (Y0.filter fun y => decide (P (toVecD D.d y))).length = (N.filter P).card := by
    intro P _
    have hfil : (Y0.map (toVecD D.d)).filter (fun v => decide (P v)) =
        (Y0.filter fun y => decide (P (toVecD D.d y))).map (toVecD D.d) := by
      rw [List.filter_map]; rfl
    have hfinset : N.filter P = ((Y0.map (toVecD D.d)).filter (fun v => decide (P v))).toFinset := by
      ext v
      simp [hN, List.mem_filter]
    rw [hfinset, List.toFinset_card_of_nodup (hnd.filter _), hfil, List.length_map]
  rw [key (fun v => r ^ (e + 1) • v = v), key (fun v => (h * r * h⁻¹) ^ (e + 1) • v = v)]
  symm
  apply fix_card_conj
  intro g v hv
  simp only [hN, List.mem_toFinset, List.mem_map] at hv ⊢
  obtain ⟨y, hy, rfl⟩ := hv
  obtain ⟨y', hy', e'⟩ := hinv g y hy
  exact ⟨y', hy', e'.symm⟩

end CFSG.LeanEval.Ore.Co2M
