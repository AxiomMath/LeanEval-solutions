module

public import LeanEval.Ore.Lie.F4.GaussH2Gen
public import LeanEval.Ore.Lie.F4.GaussH2Poly
public import LeanEval.Ore.Lie.F4.GaussH2LvlA
public import LeanEval.Ore.Lie.F4.GaussH2LvlAux
public import LeanEval.Ore.Lie.F4.GaussCoord

/-!
# H2′ base case: height levels of matrices and the matrix cores.

`wtF i` is the height-weight of the label at position `i` (position `0` is the highest root,
position `nLab-1` the lowest).  `RaisesHt m A`: every nonzero entry `A[a,c]` has
`wt a ≥ wt c + m` (A raises height by ≥ m); `LowersHt m A`: `wt a + m ≤ wt c`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Chevalley CFSG.LieType.Chevalley.EvenOddRadical

variable {τ : Tag} {K : Type} [Field K]

/-- Height weight of the label at position `i`. -/
@[expose] def wtF (τ : Tag) (i : Fin (nLab τ)) : ℤ := ((posEquiv τ).symm i).weight

@[expose] def RaisesHt (m : ℕ) (A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K) : Prop :=
  ∀ a c, A a c ≠ 0 → wtF τ c + m ≤ wtF τ a

@[expose] def LowersHt (m : ℕ) (A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K) : Prop :=
  ∀ a c, A a c ≠ 0 → wtF τ a + m ≤ wtF τ c

/-- `F_j` lowers the height weight by exactly one. -/
theorem Fmat_shift {s c : Fin (nLab τ)} {i : Fin τ.rank} (h : Fmat τ K i s c ≠ 0) :
    wtF τ s + 1 = wtF τ c := Fmat_shift_label h

/-- `E_j` raises the height weight by exactly one. -/
theorem Emat_shift {i : Fin τ.rank} {s c : Fin (nLab τ)} (h : Emat τ K i s c ≠ 0) :
    wtF τ s = wtF τ c + 1 := Emat_shift_label h

theorem wtF_top (hpos : 0 < nLab τ) (a : Fin (nLab τ)) : wtF τ a ≤ wtF τ ⟨0, hpos⟩ := by
  unfold wtF
  set t := (posEquiv τ).symm ⟨0, hpos⟩ with ht
  set x := (posEquiv τ).symm a
  by_cases hxt : x = t
  · rw [hxt]
  · rcases Label.precedes_or_precedes hxt with h | h
    · have := Label.position_lt_position h
      have h0 : (posEquiv τ t).val = 0 := by rw [ht]; simp
      rw [posEquiv_val] at h0
      omega
    · exact weight_le_of_precedes h

theorem wtF_bot (hpos : 0 < nLab τ) (a : Fin (nLab τ)) :
    wtF τ ⟨nLab τ - 1, by omega⟩ ≤ wtF τ a := by
  unfold wtF
  set t := (posEquiv τ).symm ⟨nLab τ - 1, by omega⟩ with ht
  set x := (posEquiv τ).symm a
  by_cases hxt : x = t
  · rw [hxt]
  · rcases Label.precedes_or_precedes hxt with h | h
    · exact weight_le_of_precedes h
    · have := Label.position_lt_position h
      have h0 : (posEquiv τ t).val = nLab τ - 1 := by rw [ht]; simp
      have h1 := (posEquiv τ x).isLt
      rw [posEquiv_val] at h0 h1
      omega

/-- Lowering core: if `A` raises height by `≥ m` and has a nonzero entry of shift exactly `m`,
then some `F_j` has nonzero commutator entry at shift `m-1`. -/
theorem lower_exists_j (hU : UnitStr τ K) {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K) (hA : RaisesHt m A)
    (hne : ∃ r c, wtF τ r = wtF τ c + m ∧ A r c ≠ 0) :
    ∃ (j : Fin τ.rank) (r c : Fin (nLab τ)), wtF τ r + 1 = wtF τ c + m ∧
      (A * Fmat τ K j - Fmat τ K j * A) r c ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨r0, c0, hw0, hA0⟩ := hne
  set B : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K :=
    Matrix.of fun a c => if wtF τ a = wtF τ c + m then A a c else 0 with hB
  have hcomm : ∀ j, Fmat τ K j * B = B * Fmat τ K j := by
    intro j
    ext r c
    simp only [Matrix.mul_apply]
    by_cases hrc : wtF τ r + 1 = wtF τ c + m
    · have h1 := hcon j r c hrc
      simp only [Matrix.sub_apply, Matrix.mul_apply, sub_eq_zero] at h1
      calc ∑ s, Fmat τ K j r s * B s c = ∑ s, Fmat τ K j r s * A s c := by
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hF : Fmat τ K j r s = 0
            · simp [hF]
            · have := Fmat_shift hF
              have hB' : B s c = A s c := by simp only [hB, Matrix.of_apply]; rw [if_pos (by omega)]
              rw [hB']
        _ = ∑ s, A r s * Fmat τ K j s c := h1.symm
        _ = ∑ s, B r s * Fmat τ K j s c := by
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hF : Fmat τ K j s c = 0
            · simp [hF]
            · have := Fmat_shift hF
              have hB' : B r s = A r s := by simp only [hB, Matrix.of_apply]; rw [if_pos (by omega)]
              rw [hB']
    · have hz1 : ∀ s ∈ (Finset.univ : Finset (Fin (nLab τ))), Fmat τ K j r s * B s c = 0 := by
        intro s _
        by_contra hne'
        have h1 : Fmat τ K j r s ≠ 0 := left_ne_zero_of_mul hne'
        have h2 : B s c ≠ 0 := right_ne_zero_of_mul hne'
        have := Fmat_shift h1
        simp only [hB, Matrix.of_apply] at h2
        split_ifs at h2 with h3
        · omega
        · exact h2 rfl
      have hz2 : ∀ s ∈ (Finset.univ : Finset (Fin (nLab τ))), B r s * Fmat τ K j s c = 0 := by
        intro s _
        by_contra hne'
        have h1 : Fmat τ K j s c ≠ 0 := right_ne_zero_of_mul hne'
        have h2 : B r s ≠ 0 := left_ne_zero_of_mul hne'
        have := Fmat_shift h1
        simp only [hB, Matrix.of_apply] at h2
        split_ifs at h2 with h3
        · omega
        · exact h2 rfl
      rw [Finset.sum_eq_zero hz1, Finset.sum_eq_zero hz2]
  have h0 : ∀ (hpos : 0 < nLab τ) (a : Fin (nLab τ)), B a ⟨0, hpos⟩ = 0 := by
    intro hpos a
    simp only [hB, Matrix.of_apply]
    split_ifs with h
    · have := wtF_top hpos a
      omega
    · rfl
  have hz := gen_F hU B hcomm h0
  have : B r0 c0 = A r0 c0 := by simp only [hB, Matrix.of_apply]; rw [if_pos hw0]
  rw [hz] at this
  exact hA0 this.symm

/-- Raising core (mirror): `A` lowers height by `≥ m`, has a nonzero entry of shift exactly `-m`. -/
theorem raise_exists_j (hU : UnitStr τ K) {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K) (hA : LowersHt m A)
    (hne : ∃ r c, wtF τ c = wtF τ r + m ∧ A r c ≠ 0) :
    ∃ (j : Fin τ.rank) (r c : Fin (nLab τ)), wtF τ r + m = wtF τ c + 1 ∧
      (Emat τ K j * A - A * Emat τ K j) r c ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨r0, c0, hw0, hA0⟩ := hne
  set B : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K :=
    Matrix.of fun a c => if wtF τ c = wtF τ a + m then A a c else 0 with hB
  have hcomm : ∀ j, Emat τ K j * B = B * Emat τ K j := by
    intro j
    ext r c
    simp only [Matrix.mul_apply]
    by_cases hrc : wtF τ r + m = wtF τ c + 1
    · have h1 := hcon j r c hrc
      simp only [Matrix.sub_apply, Matrix.mul_apply, sub_eq_zero] at h1
      calc ∑ s, Emat τ K j r s * B s c = ∑ s, Emat τ K j r s * A s c := by
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hF : Emat τ K j r s = 0
            · simp [hF]
            · have := Emat_shift hF
              have hB' : B s c = A s c := by simp only [hB, Matrix.of_apply]; rw [if_pos (by omega)]
              rw [hB']
        _ = ∑ s, A r s * Emat τ K j s c := h1
        _ = ∑ s, B r s * Emat τ K j s c := by
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hF : Emat τ K j s c = 0
            · simp [hF]
            · have := Emat_shift hF
              have hB' : B r s = A r s := by simp only [hB, Matrix.of_apply]; rw [if_pos (by omega)]
              rw [hB']
    · have hz1 : ∀ s ∈ (Finset.univ : Finset (Fin (nLab τ))), Emat τ K j r s * B s c = 0 := by
        intro s _
        by_contra hne'
        have h1 : Emat τ K j r s ≠ 0 := left_ne_zero_of_mul hne'
        have h2 : B s c ≠ 0 := right_ne_zero_of_mul hne'
        have := Emat_shift h1
        simp only [hB, Matrix.of_apply] at h2
        split_ifs at h2 with h3
        · omega
        · exact h2 rfl
      have hz2 : ∀ s ∈ (Finset.univ : Finset (Fin (nLab τ))), B r s * Emat τ K j s c = 0 := by
        intro s _
        by_contra hne'
        have h1 : Emat τ K j s c ≠ 0 := right_ne_zero_of_mul hne'
        have h2 : B r s ≠ 0 := left_ne_zero_of_mul hne'
        have := Emat_shift h1
        simp only [hB, Matrix.of_apply] at h2
        split_ifs at h2 with h3
        · omega
        · exact h2 rfl
      rw [Finset.sum_eq_zero hz1, Finset.sum_eq_zero hz2]
  have h0 : ∀ (hpos : 0 < nLab τ) (a : Fin (nLab τ)), B a ⟨nLab τ - 1, by omega⟩ = 0 := by
    intro hpos a
    have hb := wtF_bot hpos a
    simp only [hB, Matrix.of_apply]
    split_ifs with h
    · omega
    · rfl
  have hz := gen_E hU B hcomm h0
  have : B r0 c0 = A r0 c0 := by simp only [hB, Matrix.of_apply]; rw [if_pos hw0]
  rw [hz] at this
  exact hA0 this.symm


theorem raisesHt_of_labelRaises {m : ℕ} {T : Module.End K (RootModule τ K)}
    (h : LabelRaises (gradeBy (htHom τ)) (m : ℝ) T) :
    RaisesHt m (natMat τ K T) := by
  intro a c hne
  rw [← (posEquiv τ).apply_symm_apply a, ← (posEquiv τ).apply_symm_apply c,
    natMat_apply_posEquiv] at hne
  have := h _ _ hne
  rw [gradeBy_htHom, gradeBy_htHom] at this
  unfold wtF
  try simp only [Equiv.symm_apply_apply]
  exact_mod_cast this

theorem lowersHt_of_labelRaises {m : ℕ} {T : Module.End K (RootModule τ K)}
    (h : LabelRaises (gradeBy (-htHom τ)) (m : ℝ) T) :
    LowersHt m (natMat τ K T) := by
  intro a c hne
  rw [← (posEquiv τ).apply_symm_apply a, ← (posEquiv τ).apply_symm_apply c,
    natMat_apply_posEquiv] at hne
  have := h _ _ hne
  simp only [gradeBy, AddMonoidHom.neg_apply] at this
  have e : ∀ l : Label τ, htHom τ l.latticeWeight = (l.weight : ℝ) := fun l => gradeBy_htHom l
  rw [e, e] at this
  unfold wtF
  try simp only [Equiv.symm_apply_apply]
  have h3 : (((posEquiv τ).symm a).weight : ℝ) + m ≤ ((posEquiv τ).symm c).weight := by linarith
  exact_mod_cast h3


/-- Elements of `U⁺` raise the height weight by `≥ 1` (`rootSpan_le_labelRaisingSubgroup` with the
height homomorphism). -/
theorem raisesHt_one_of_pos {U : ModGL τ K} (hU : U ∈ posUnipotent τ K) :
    RaisesHt 1 (natMat τ K (U : Module.End K (RootModule τ K)) - 1) := by
  have hU' : U ∈ labelRaisingSubgroup τ K (gradeBy (htHom τ)) 1 zero_le_one :=
    rootSpan_le_labelRaisingSubgroup (htHom τ) zero_le_one
      (X := {α | IsRoot τ α ∧ 0 < height α})
      (fun α hα => ⟨hα.1, by simp only [htHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; exact_mod_cast hα.2⟩) hU
  have e : natMat τ K (U : Module.End K (RootModule τ K)) - 1 =
      natMat τ K ((U : Module.End K (RootModule τ K)) - 1) := by simp
  rw [e]
  exact raisesHt_of_labelRaises (m := 1) (by simpa using hU'.1)

/-- If all simple coordinates of `U ∈ U⁺` vanish then `U` raises height by `≥ 2`
(use `Rad_raises`-type grading for each `i`: degree w.r.t. `J = {i}`; an entry of height shift `1`
has all lattice-coordinates `γ_i ≤ 0` while `height γ = 1`, contradiction). -/
theorem raisesHt_two_of_coord_zero {U : ModGL τ K} (hU : U ∈ posUnipotent τ K)
    (h0 : ∀ i : Fin τ.rank, Coord τ K i U 0) :
    RaisesHt 2 (natMat τ K (U : Module.End K (RootModule τ K)) - 1) := by
  have e : natMat τ K (U : Module.End K (RootModule τ K)) - 1 =
      natMat τ K ((U : Module.End K (RootModule τ K)) - 1) := by simp
  intro a c hne
  have h1 := raisesHt_one_of_pos hU a c hne
  rw [← (posEquiv τ).apply_symm_apply a, ← (posEquiv τ).apply_symm_apply c, e,
    natMat_apply_posEquiv] at hne
  unfold wtF at h1 ⊢
  try simp only [Equiv.symm_apply_apply] at h1 ⊢
  have := two_le_of_deg (a := (posEquiv τ).symm a) (c := (posEquiv τ).symm c) (by exact_mod_cast h1)
    (fun i => by
      have hRad : U ∈ Rad τ K i := by
        obtain ⟨q, hq, hU'⟩ := h0 i
        rw [hU', xUnit_zero, mul_one]; exact hq
      have h : U ∈ labelRaisingSubgroup τ K (gradeBy (degreeHom τ {i})) 1 zero_le_one :=
        rootSpan_le_labelRaisingSubgroup (degreeHom τ {i}) zero_le_one
          (X := parabolicRadicalRoots τ {i})
          (fun α hα => ⟨hα.1.1, by
            rw [degreeHom_apply]; exact_mod_cast one_le_parabolicDegree_of_mem hα⟩) hRad
      have := h.1 _ _ hne
      simpa [gradeBy] using this)
  exact_mod_cast this

theorem lowersHt_one_of_neg {V : ModGL τ K} (hV : V ∈ negUnipotent τ K) :
    LowersHt 1 (natMat τ K (V : Module.End K (RootModule τ K)) - 1) := by
  have hV' : V ∈ labelRaisingSubgroup τ K (gradeBy (-htHom τ)) 1 zero_le_one :=
    rootSpan_le_labelRaisingSubgroup (-htHom τ) zero_le_one
      (X := {α | IsRoot τ α ∧ height α < 0})
      (fun α hα => ⟨hα.1, by
        simp only [AddMonoidHom.neg_apply, htHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have h2 : height α < 0 := hα.2
        have : height α ≤ -1 := by omega
        have : ((height α : ℤ) : ℝ) ≤ -1 := by exact_mod_cast this
        linarith⟩) hV
  have e : natMat τ K (V : Module.End K (RootModule τ K)) - 1 =
      natMat τ K ((V : Module.End K (RootModule τ K)) - 1) := by simp
  rw [e]
  exact lowersHt_of_labelRaises (m := 1) (by simpa using hV'.1)

/-- Mirror: `NegRad i ≤ oppRadical {i}` (`map_conj_longest_parabolicRadical_le`), which is
`(-degree_i)`-raising by `1` (`oppRadical_le_labelRaisingSubgroup`). -/
theorem lowersHt_two_of_negRad {V : ModGL τ K} (hV : V ∈ negUnipotent τ K)
    (h0 : ∀ i : Fin τ.rank, V ∈ NegRad τ K i) :
    LowersHt 2 (natMat τ K (V : Module.End K (RootModule τ K)) - 1) := by
  have e : natMat τ K (V : Module.End K (RootModule τ K)) - 1 =
      natMat τ K ((V : Module.End K (RootModule τ K)) - 1) := by simp
  intro a c hne
  have h1 := lowersHt_one_of_neg hV a c hne
  rw [← (posEquiv τ).apply_symm_apply a, ← (posEquiv τ).apply_symm_apply c, e,
    natMat_apply_posEquiv] at hne
  unfold wtF at h1 ⊢
  try simp only [Equiv.symm_apply_apply] at h1 ⊢
  have := two_le_of_deg (a := (posEquiv τ).symm c) (c := (posEquiv τ).symm a) (by exact_mod_cast h1)
    (fun i => by
      have hO : V ∈ oppRadical τ K {i} := NegRad_le_opp i (h0 i)
      have h := (oppRadical_le_labelRaisingSubgroup (K := K) {i}) hO
      have := h.1 _ _ hne
      simp only [gradeBy, AddMonoidHom.neg_apply] at this
      linarith)
  exact_mod_cast this

end CFSG.LeanEval.Ore.Chev
