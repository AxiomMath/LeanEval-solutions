module

public import LeanEval.Ore.Lie.POmegaOdd.LeviDecomp
public import LeanEval.Ore.Lie.POmegaOdd.Weak
public import LeanEval.Ore.Lie.POmegaOdd.Compound
public import LeanEval.Ore.Lie.POmegaOdd.Regular

/-!
# Regularity of `Lev(s)` on `Q^±` for weakly regular `s`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem act_lev_z_vec (A : GL (Fin n) K) : act (lev A) (Pi.single (.inr (.inr ())) 1 : Ix n → K) =
    Pi.single (.inr (.inr ())) 1 := by
  funext a
  rcases a with i | i | ⟨⟩ <;> simp [act, Matrix.mulVec, dotProduct, lev_val, levMat, Fintype.sum_sum_type,
    Pi.single_apply]

/-- vectors supported on side `b`. -/
def OnSide (n : ℕ) (b : Bool) (v : Ix n → K) : Prop := ∀ a, (∀ k, a ≠ sd n b k) → v a = 0

theorem onSide_lev (A : GL (Fin n) K) (b : Bool) {v : Ix n → K} (hv : OnSide n b v) :
    OnSide n b (act (lev A) v) := by
  intro a ha
  rcases a with i | i | ⟨⟩
  · cases b
    · exact absurd (by simp [sd]) (ha i)
    · rw [act_lev_e]
      exact Finset.sum_eq_zero fun j _ => by
        rw [hv (.inl j) (fun k => by simp [sd])]; simp
  · cases b
    · rw [act_lev_f]
      exact Finset.sum_eq_zero fun j _ => by
        rw [hv (.inr (.inl j)) (fun k => by simp [sd])]; simp
    · exact absurd (by simp [sd]) (ha i)
  · rw [act_lev_z]; exact hv _ (fun k => (sd_ne_z b k).symm)

theorem fixed_of_onSide {q : GL (Ix n) K} {b : Bool} (hq : q ∈ fixCols n K b) {v : Ix n → K}
    (hv : OnSide n b v) : act q v = v := by
  have hdec : v = ∑ k, v (sd n b k) • (Pi.single (sd n b k) 1 : Ix n → K) := by
    funext a
    rcases ix_cases b a with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [hv _ (fun k => (sd_ne_z b k).symm)]
      simp [Finset.sum_apply, Pi.single_apply, (sd_ne_z b _)]
    · simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        have : sd n b k ≠ sd n b j := by
          cases b <;> simp [sd, Ne.symm hj]
        simp [this]
      · simp
    · rw [hv _ (fun k' => (sd_ne_osd b k' k).symm)]
      simp [Finset.sum_apply, Pi.single_apply, (sd_ne_osd b _ k).symm]
  conv_lhs => rw [hdec]
  have : act q (∑ k, v (sd n b k) • (Pi.single (sd n b k) 1 : Ix n → K)) =
      ∑ k, v (sd n b k) • act q (Pi.single (sd n b k) 1) := by
    simp only [act]
    rw [Matrix.mulVec_sum]
    simp [Matrix.mulVec_smul]
  rw [this]
  simp only [hq _]
  exact hdec.symm

theorem lev_dep (A : GL (Fin n) K) (b : Bool) (i : Fin n) {w w' : Ix n → K}
    (h : ∀ j, w (osd n b j) = w' (osd n b j)) : act (lev A) w (osd n b i) = act (lev A) w' (osd n b i) := by
  cases b
  · have e : ∀ j, osd n false j = (.inr (.inl j) : Ix n) := fun j => by simp [osd, sd]
    simp only [e] at *
    rw [act_lev_f, act_lev_f]
    exact Finset.sum_congr rfl fun j _ => by rw [h j]
  · have e : ∀ j, osd n true j = (.inl j : Ix n) := fun j => by simp [osd, sd]
    simp only [e] at *
    rw [act_lev_e, act_lev_e]
    exact Finset.sum_congr rfl fun j _ => by rw [h j]

theorem lev_normalizes_Qs (b : Bool) (s : GL (Fin n) K) {q : GL (Ix n) K} (hq : q ∈ Qs n K b) :
    lev s * q * (lev s)⁻¹ ∈ Qs n K b := by
  obtain ⟨hI, hc, hr, hz⟩ := hq
  have hinv : (lev s)⁻¹ = lev s⁻¹ := (levHom.map_inv s).symm
  refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ (lev_mem_iso s) hI) (Subgroup.inv_mem _ (lev_mem_iso s)), ?_, ?_, ?_⟩
  · intro j
    rw [act_mul, act_mul]
    have h1 : OnSide n b (act (lev s)⁻¹ (Pi.single (sd n b j) 1)) := by
      rw [hinv]
      apply onSide_lev
      intro a ha
      have : a ≠ sd n b j := fun h => ha j h
      simp [Pi.single_apply, this]
    rw [fixed_of_onSide hc h1, act_act_inv]
  · intro v i
    rw [act_mul, act_mul]
    have := lev_dep s b i (w := act q (act (lev s)⁻¹ v)) (w' := act (lev s)⁻¹ v)
      (fun j => hr _ j)
    rw [this, act_act_inv]
  · rw [entry_eq_act n _ (.inr (.inr ())) (.inr (.inr ())), act_mul, act_mul, hinv, act_lev_z_vec,
      act_lev_z, ← entry_eq_act n q, hz]

section CentFalse

variable {q : GL (Ix n) K}

theorem qF_col (hq : q ∈ Qs n K false) (a : Ix n) (j : Fin n) :
    (q : Matrix (Ix n) (Ix n) K) a (.inl j) = if a = .inl j then 1 else 0 := by
  have := congrFun (hq.2.1 j) a
  have e : sd n false j = .inl j := by simp [sd]
  rw [e, ← entry_eq_act] at this
  simpa [Pi.single_apply] using this

theorem qF_row (hq : q ∈ Qs n K false) (i : Fin n) (b : Ix n) :
    (q : Matrix (Ix n) (Ix n) K) (.inr (.inl i)) b = if b = .inr (.inl i) then 1 else 0 := by
  have := hq.2.2.1 (Pi.single b 1) i
  have e : osd n false i = .inr (.inl i) := by simp [osd, sd]
  rw [e, ← entry_eq_act] at this
  simpa [Pi.single_apply, eq_comm] using this

theorem qF_zz (hq : q ∈ Qs n K false) : (q : Matrix (Ix n) (Ix n) K) (.inr (.inr ())) (.inr (.inr ())) = 1 := hq.2.2.2

theorem commE (s : GL (Fin n) K) (hc : q * lev s = lev s * q) (a b : Ix n) :
    ∑ c, (q : Matrix (Ix n) (Ix n) K) a c * (lev s : Matrix (Ix n) (Ix n) K) c b =
      ∑ c, (lev s : Matrix (Ix n) (Ix n) K) a c * (q : Matrix (Ix n) (Ix n) K) c b := by
  have := congrFun (congrFun (congrArg (fun m : GL (Ix n) K => (m : Matrix (Ix n) (Ix n) K)) hc) a) b
  simpa [Units.val_mul, Matrix.mul_apply] using this

theorem cent_x (s : GL (Fin n) K) (hs : (((s : Matrix (Fin n) (Fin n) K) - 1).det ≠ 0))
    (hq : q ∈ Qs n K false) (hc : q * lev s = lev s * q) (i : Fin n) :
    (q : Matrix (Ix n) (Ix n) K) (.inl i) (.inr (.inr ())) = 0 := by
  have h := fun i => commE s hc (.inl i) (.inr (.inr ()))
  simp only [lev_val, levMat, Fintype.sum_sum_type, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero, zero_add,
    Finset.univ_unique, Finset.sum_singleton] at h
  set x : Fin n → K := fun i => (q : Matrix (Ix n) (Ix n) K) (.inl i) (.inr (.inr ())) with hx
  have h0 : ((s : Matrix (Fin n) (Fin n) K) - 1) *ᵥ x = 0 := by
    funext i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.zero_apply]
    have := h i
    simp only [Matrix.mulVec, dotProduct, hx] at *
    rw [← this]; ring
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hs h0) i

theorem cent_c (s : GL (Fin n) K) (hs : (((s : Matrix (Fin n) (Fin n) K) - 1).det ≠ 0))
    (hq : q ∈ Qs n K false) (hc : q * lev s = lev s * q) (j : Fin n) :
    (q : Matrix (Ix n) (Ix n) K) (.inr (.inr ())) (.inr (.inl j)) = 0 := by
  have h := fun j => commE s hc (.inr (.inr ())) (.inr (.inl j))
  simp only [lev_val, levMat, Fintype.sum_sum_type, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero, zero_add,
    Finset.univ_unique, Finset.sum_singleton] at h
  set c : Fin n → K := fun j => (q : Matrix (Ix n) (Ix n) K) (.inr (.inr ())) (.inr (.inl j)) with hcdef
  have h1 : c = ((s⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ c := by
    funext j
    have := h j
    simp only [Matrix.mulVec, dotProduct, hcdef, Matrix.transpose_apply] at *
    rw [← this]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have h2 : ((s : Matrix (Fin n) (Fin n) K) - 1) *ᵥ c = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have : (s : Matrix (Fin n) (Fin n) K) *ᵥ c = c := by
      conv_lhs => rw [h1]
      rw [Matrix.mulVec_mulVec]
      simp
    rw [this, sub_self]
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hs h2) j

theorem cent_Y_diag (hq : q ∈ Qs n K false) (hc0 : ∀ j, (q : Matrix (Ix n) (Ix n) K) (.inr (.inr ())) (.inr (.inl j)) = 0)
    (j : Fin n) : (q : Matrix (Ix n) (Ix n) K) (.inl j) (.inr (.inl j)) = 0 := by
  have h := Q_act_of_mem hq.1 (Pi.single (.inr (.inl j)) 1 : Ix n → K)
  have hv : ∀ a, act q (Pi.single (.inr (.inl j)) 1 : Ix n → K) a = (q : Matrix (Ix n) (Ix n) K) a (.inr (.inl j)) :=
    fun a => (entry_eq_act n q a _).symm
  simp only [StatedQuadOdd, hv, hc0, qF_row hq] at h
  simpa [Pi.single_apply] using h

theorem cent_Y_alt (hq : q ∈ Qs n K false) (hc0 : ∀ j, (q : Matrix (Ix n) (Ix n) K) (.inr (.inr ())) (.inr (.inl j)) = 0)
    (i j : Fin n) : (q : Matrix (Ix n) (Ix n) K) (.inl i) (.inr (.inl j)) =
      - (q : Matrix (Ix n) (Ix n) K) (.inl j) (.inr (.inl i)) := by
  have h := Bf_act_of_mem hq.1 (Pi.single (.inr (.inl i)) 1 : Ix n → K) (Pi.single (.inr (.inl j)) 1)
  have hv : ∀ (i : Fin n) a, act q (Pi.single (.inr (.inl i)) 1 : Ix n → K) a = (q : Matrix (Ix n) (Ix n) K) a (.inr (.inl i)) :=
    fun i a => (entry_eq_act n q a _).symm
  simp only [Bf, hv, hc0, qF_row hq] at h
  simp [Pi.single_apply, Finset.sum_add_distrib] at h
  linear_combination h

theorem cent_false (s : GL (Fin n) K) (hs : WeakReg (s : Matrix (Fin n) (Fin n) K))
    (hq : q ∈ Qs n K false) (hc : q * lev s = lev s * q) : q = 1 := by
  have hc0 := cent_c s hs.1 hq hc
  have hx0 := cent_x s hs.1 hq hc
  set Ym : Matrix (Fin n) (Fin n) K := fun i j => (q : Matrix (Ix n) (Ix n) K) (.inl i) (.inr (.inl j)) with hYm
  have hcomm : Ym * (((s⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ = (s : Matrix (Fin n) (Fin n) K) * Ym := by
    ext i j
    have h := commE s hc (.inl i) (.inr (.inl j))
    simp only [lev_val, levMat, Fintype.sum_sum_type, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero, zero_add,
      Finset.univ_unique, Finset.sum_singleton] at h
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact h
  have hfix : (s : Matrix (Fin n) (Fin n) K) * Ym * (s : Matrix (Fin n) (Fin n) K)ᵀ = Ym := by
    rw [← hcomm, Matrix.mul_assoc, ← Matrix.transpose_mul]
    simp
  have hY0 : Ym = 0 := alt_fixed_zero _ Ym hs.2 (fun i j => cent_Y_alt hq hc0 i j)
    (fun i => cent_Y_diag hq hc0 i) hfix
  have hY' : ∀ i j, (q : Matrix (Ix n) (Ix n) K) (.inl i) (.inr (.inl j)) = 0 := fun i j => by
    have := congrFun (congrFun hY0 i) j
    simpa [hYm] using this
  ext a b
  rw [Units.val_one]
  rcases a with i | i | ⟨⟩ <;> rcases b with j | j | ⟨⟩
  · rw [qF_col hq]; simp [Matrix.one_apply]
  · rw [hY']; simp [Matrix.one_apply]
  · rw [hx0]; simp [Matrix.one_apply]
  · rw [qF_col hq]; simp [Matrix.one_apply]
  · rw [qF_row hq]; simp [Matrix.one_apply, eq_comm]
  · rw [qF_row hq]; simp [Matrix.one_apply]
  · rw [qF_col hq]; simp [Matrix.one_apply]
  · rw [hc0]; simp [Matrix.one_apply]
  · rw [qF_zz hq]; simp [Matrix.one_apply]

end CentFalse

section CentTrue

variable {q : GL (Ix n) K}

theorem qT_col (hq : q ∈ Qs n K true) (a : Ix n) (j : Fin n) :
    (q : Matrix (Ix n) (Ix n) K) a (.inr (.inl j)) = if a = .inr (.inl j) then 1 else 0 := by
  have := congrFun (hq.2.1 j) a
  have e : sd n true j = .inr (.inl j) := by simp [sd]
  rw [e, ← entry_eq_act] at this
  simpa [Pi.single_apply] using this

theorem qT_row (hq : q ∈ Qs n K true) (i : Fin n) (b : Ix n) :
    (q : Matrix (Ix n) (Ix n) K) (.inl i) b = if b = .inl i then 1 else 0 := by
  have := hq.2.2.1 (Pi.single b 1) i
  have e : osd n true i = .inl i := by simp [osd, sd]
  rw [e, ← entry_eq_act] at this
  simpa [Pi.single_apply, eq_comm] using this

theorem cent_xT (s : GL (Fin n) K) (hs : (((s : Matrix (Fin n) (Fin n) K) - 1).det ≠ 0))
    (hq : q ∈ Qs n K true) (hc : q * lev s = lev s * q) (i : Fin n) :
    (q : Matrix (Ix n) (Ix n) K) (.inr (.inl i)) (.inr (.inr ())) = 0 := by
  have h := fun i => commE s hc (.inr (.inl i)) (.inr (.inr ()))
  simp only [lev_val, levMat, Fintype.sum_sum_type, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero, zero_add,
    Finset.univ_unique, Finset.sum_singleton] at h
  set x : Fin n → K := fun i => (q : Matrix (Ix n) (Ix n) K) (.inr (.inl i)) (.inr (.inr ())) with hx
  have h1 : x = ((s⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ x := by
    funext i
    have := h i
    simp only [Matrix.mulVec, dotProduct, hx, Matrix.transpose_apply] at *
    rw [this]
  have h0 : ((s : Matrix (Fin n) (Fin n) K)ᵀ - 1) *ᵥ x = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have : (s : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ x = x := by
      conv_lhs => rw [h1]
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
      simp
    rw [this, sub_self]
  have hdet : ((s : Matrix (Fin n) (Fin n) K)ᵀ - 1).det ≠ 0 := by
    rw [← Matrix.transpose_one, ← Matrix.transpose_sub, Matrix.det_transpose]; exact hs
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet h0) i

theorem cent_cT (s : GL (Fin n) K) (hs : (((s : Matrix (Fin n) (Fin n) K) - 1).det ≠ 0))
    (hq : q ∈ Qs n K true) (hc : q * lev s = lev s * q) (j : Fin n) :
    (q : Matrix (Ix n) (Ix n) K) (.inr (.inr ())) (.inl j) = 0 := by
  have h := fun j => commE s hc (.inr (.inr ())) (.inl j)
  simp only [lev_val, levMat, Fintype.sum_sum_type, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero, zero_add,
    Finset.univ_unique, Finset.sum_singleton] at h
  set c : Fin n → K := fun j => (q : Matrix (Ix n) (Ix n) K) (.inr (.inr ())) (.inl j) with hcdef
  have h0 : ((s : Matrix (Fin n) (Fin n) K)ᵀ - 1) *ᵥ c = 0 := by
    funext j
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.zero_apply]
    have := h j
    simp only [Matrix.mulVec, dotProduct, hcdef, Matrix.transpose_apply] at *
    refine sub_eq_zero.2 (Eq.trans ?_ this)
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hdet : ((s : Matrix (Fin n) (Fin n) K)ᵀ - 1).det ≠ 0 := by
    rw [← Matrix.transpose_one, ← Matrix.transpose_sub, Matrix.det_transpose]; exact hs
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet h0) j

theorem cent_YT_diag (hq : q ∈ Qs n K true) (hc0 : ∀ j, (q : Matrix (Ix n) (Ix n) K) (.inr (.inr ())) (.inl j) = 0)
    (j : Fin n) : (q : Matrix (Ix n) (Ix n) K) (.inr (.inl j)) (.inl j) = 0 := by
  have h := Q_act_of_mem hq.1 (Pi.single (.inl j) 1 : Ix n → K)
  have hv : ∀ a, act q (Pi.single (.inl j) 1 : Ix n → K) a = (q : Matrix (Ix n) (Ix n) K) a (.inl j) :=
    fun a => (entry_eq_act n q a _).symm
  simp only [StatedQuadOdd, hv, hc0, qT_row hq] at h
  simpa [Pi.single_apply] using h

theorem cent_YT_alt (hq : q ∈ Qs n K true) (hc0 : ∀ j, (q : Matrix (Ix n) (Ix n) K) (.inr (.inr ())) (.inl j) = 0)
    (i j : Fin n) : (q : Matrix (Ix n) (Ix n) K) (.inr (.inl i)) (.inl j) =
      - (q : Matrix (Ix n) (Ix n) K) (.inr (.inl j)) (.inl i) := by
  have h := Bf_act_of_mem hq.1 (Pi.single (.inl i) 1 : Ix n → K) (Pi.single (.inl j) 1)
  have hv : ∀ (i : Fin n) a, act q (Pi.single (.inl i) 1 : Ix n → K) a = (q : Matrix (Ix n) (Ix n) K) a (.inl i) :=
    fun i a => (entry_eq_act n q a _).symm
  simp only [Bf, hv, hc0, qT_row hq] at h
  simp [Pi.single_apply, Finset.sum_add_distrib] at h
  linear_combination h

theorem cent_true (s : GL (Fin n) K) (hs : WeakReg (s : Matrix (Fin n) (Fin n) K))
    (hq : q ∈ Qs n K true) (hc : q * lev s = lev s * q) : q = 1 := by
  have hc0 := cent_cT s hs.1 hq hc
  have hx0 := cent_xT s hs.1 hq hc
  set Ym : Matrix (Fin n) (Fin n) K := fun i j => (q : Matrix (Ix n) (Ix n) K) (.inr (.inl i)) (.inl j) with hYm
  have hcomm : Ym * (s : Matrix (Fin n) (Fin n) K) = (((s⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ * Ym := by
    ext i j
    have h := commE s hc (.inr (.inl i)) (.inl j)
    simp only [lev_val, levMat, Fintype.sum_sum_type, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero, zero_add,
      Finset.univ_unique, Finset.sum_singleton] at h
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact h
  have hfix : (s : Matrix (Fin n) (Fin n) K)ᵀ * Ym * ((s : Matrix (Fin n) (Fin n) K)ᵀ)ᵀ = Ym := by
    rw [Matrix.transpose_transpose, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, ← Matrix.transpose_mul]
    simp
  have hY0 : Ym = 0 := alt_fixed_zero _ Ym (weak_transpose hs.2) (fun i j => cent_YT_alt hq hc0 i j)
    (fun i => cent_YT_diag hq hc0 i) hfix
  have hY' : ∀ i j, (q : Matrix (Ix n) (Ix n) K) (.inr (.inl i)) (.inl j) = 0 := fun i j => by
    have := congrFun (congrFun hY0 i) j
    simpa [hYm] using this
  ext a b
  rw [Units.val_one]
  rcases a with i | i | ⟨⟩ <;> rcases b with j | j | ⟨⟩
  · rw [qT_row hq]; simp [Matrix.one_apply, eq_comm]
  · rw [qT_col hq]; simp [Matrix.one_apply]
  · rw [qT_row hq]; simp [Matrix.one_apply]
  · rw [hY']; simp [Matrix.one_apply]
  · rw [qT_col hq]; simp [Matrix.one_apply, eq_comm]
  · rw [hx0]; simp [Matrix.one_apply]
  · rw [hc0]; simp [Matrix.one_apply]
  · rw [qT_col hq]; simp [Matrix.one_apply]
  · rw [hq.2.2.2]; simp [Matrix.one_apply]

end CentTrue

/-- **(B) Regularity.** If `s` is weakly regular then `Lev(s)` acts fixed-point-freely on `Q^±`, hence
`x ↦ x Lev(s) x⁻¹ Lev(s)⁻¹` maps `Q^±` onto `Q^±`. -/
theorem regular_Qs [Finite K] (b : Bool) {s : GL (Fin n) K} (hs : WeakReg (s : Matrix (Fin n) (Fin n) K)) :
    ∀ w ∈ Qs n K b, ∃ x ∈ Qs n K b, w = x * lev s * x⁻¹ * (lev s)⁻¹ := by
  haveI : Finite (GL (Ix n) K) := by
    haveI := Fintype.ofFinite K
    infer_instance
  intro w hw
  obtain ⟨x, hx, hxe⟩ := regular_left_surj (Qs n K b) (lev s)
    (fun y hy => lev_normalizes_Qs b s hy)
    (fun c hc hcomm => by
      cases b
      · exact cent_false s hs hc hcomm
      · exact cent_true s hs hc hcomm) w hw
  exact ⟨x⁻¹, Subgroup.inv_mem _ hx, by rw [hxe]; group⟩

end CFSG.LeanEval.Ore