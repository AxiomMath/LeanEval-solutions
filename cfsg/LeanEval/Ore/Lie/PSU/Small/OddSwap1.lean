module

public import LeanEval.Ore.Lie.PSU.Small.Odd3
public import LeanEval.Ore.Lie.PSU.Small.Swap5

/-!
# Odd `n`: the hyperbolic transposition `E_{e0} ↔ F_{rev e0}`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- the transposition of coordinates on `(Fin m ⊕ Fin 1) ⊕ Fin m` -/
@[expose] def tauO (e0 : Fin m) : Equiv.Perm ((Fin m ⊕ Fin 1) ⊕ Fin m) :=
  Equiv.swap (Sum.inl (Sum.inl e0)) (Sum.inr (Fin.rev e0))

@[expose] def SbO (K : Type) [Field K] (e0 : Fin m) :
    Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K := (tauO e0).permMatrix K

theorem tauO_sq (e0 : Fin m) : tauO e0 * tauO e0 = 1 := Equiv.swap_mul_self _ _

theorem SbO_mul_self (e0 : Fin m) : SbO K e0 * SbO K e0 = 1 := by
  have : SbO K e0 * SbO K e0 = ((tauO e0 * tauO e0).permMatrix K) := by
    rw [Matrix.permMatrix_mul]; rfl
  rw [this, tauO_sq, Matrix.permMatrix_one]

theorem adjM_SbO (e0 : Fin m) : adjM σ (SbO K e0) = SbO K e0 := by
  ext a b
  have h2 : ∀ x, tauO e0 (tauO e0 x) = x := fun x => by
    have := congrArg (fun p : Equiv.Perm ((Fin m ⊕ Fin 1) ⊕ Fin m) => p x) (tauO_sq e0)
    simpa [Equiv.Perm.mul_apply] using this
  simp only [adjM, Matrix.transpose_apply, Matrix.map_apply, SbO, permMatrix_apply']
  by_cases h : tauO e0 b = a
  · have : tauO e0 a = b := by rw [← h, h2]
    simp [h, this]
  · have : ¬ tauO e0 a = b := fun h' => h (by rw [← h', h2])
    simp [h, this]

theorem det_SbO (e0 : Fin m) : (SbO K e0).det = -1 := by
  rw [SbO, Matrix.det_permutation, tauO, Equiv.Perm.sign_swap (by simp)]
  simp

theorem tauO_e0 (e0 : Fin m) : tauO e0 (Sum.inl (Sum.inl e0)) = Sum.inr (Fin.rev e0) :=
  Equiv.swap_apply_left _ _

theorem tauO_el (e0 : Fin m) : tauO e0 (Sum.inr (Fin.rev e0)) = Sum.inl (Sum.inl e0) :=
  Equiv.swap_apply_right _ _

theorem tauO_ne_inl (e0 i : Fin m) (h : i ≠ e0) : tauO e0 (Sum.inl (Sum.inl i)) = Sum.inl (Sum.inl i) :=
  Equiv.swap_apply_of_ne_of_ne (by simpa using h) (by simp)

theorem tauO_ne_inr (e0 j : Fin m) (h : j ≠ Fin.rev e0) : tauO e0 (Sum.inr j) = Sum.inr j :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h)

theorem tauO_mid (e0 : Fin m) (z : Fin 1) : tauO e0 (Sum.inl (Sum.inr z)) = Sum.inl (Sum.inr z) :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

section JoEntries
variable (σ)

theorem Jo_ee (i j : Fin m) :
    Jo σ (Qo K (Fin m)) (Xo (Jm K m)) (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = 0 := by
  simp [Jo, Qo]
theorem Jo_em (i : Fin m) (z : Fin 1) :
    Jo σ (Qo K (Fin m)) (Xo (Jm K m)) (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr z)) = 0 := by
  simp [Jo, Qo]
theorem Jo_me (i : Fin m) (z : Fin 1) :
    Jo σ (Qo K (Fin m)) (Xo (Jm K m)) (Sum.inl (Sum.inr z)) (Sum.inl (Sum.inl i)) = 0 := by
  simp [Jo, Qo]
theorem Jo_mm (z z' : Fin 1) :
    Jo σ (Qo K (Fin m)) (Xo (Jm K m)) (Sum.inl (Sum.inr z)) (Sum.inl (Sum.inr z')) = 1 := by
  have h1 : z = 0 := Subsingleton.elim _ _
  have h2 : z' = 0 := Subsingleton.elim _ _
  subst h1 h2; simp [Jo, Qo]
theorem Jo_ef (i j : Fin m) :
    Jo σ (Qo K (Fin m)) (Xo (Jm K m)) (Sum.inl (Sum.inl i)) (Sum.inr j) = Jm K m i j := by
  simp [Jo, Xo]
theorem Jo_mf (z : Fin 1) (j : Fin m) :
    Jo σ (Qo K (Fin m)) (Xo (Jm K m)) (Sum.inl (Sum.inr z)) (Sum.inr j) = 0 := by
  simp [Jo, Xo]
theorem Jo_fe (i j : Fin m) :
    Jo σ (Qo K (Fin m)) (Xo (Jm K m)) (Sum.inr i) (Sum.inl (Sum.inl j)) = Jm K m i j := by
  have hX : adjM σ (Xo (Jm K m)) = fromCols (Jm K m) 0 := by
    rw [Xo, adjM_fromRows, adjM_Jm, adjM_zero]
  simp [Jo, hX]
theorem Jo_fm (i : Fin m) (z : Fin 1) :
    Jo σ (Qo K (Fin m)) (Xo (Jm K m)) (Sum.inr i) (Sum.inl (Sum.inr z)) = 0 := by
  have hX : adjM σ (Xo (Jm K m)) = fromCols (Jm K m) 0 := by
    rw [Xo, adjM_fromRows, adjM_Jm, adjM_zero]
  simp [Jo, hX]
theorem Jo_ff (i j : Fin m) :
    Jo σ (Qo K (Fin m)) (Xo (Jm K m)) (Sum.inr i) (Sum.inr j) = 0 := by
  simp [Jo]

end JoEntries

theorem jm_eq (i j : Fin m) : Jm K m i j = if j = Fin.rev i then 1 else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [Jm, Matrix.of_apply]
  congr 1
  apply propext
  rw [Fin.ext_iff]
  simp [Fin.val_rev]
  omega

/-- the hyperbolic mate -/
@[expose] def mateO (m : ℕ) : ((Fin m ⊕ Fin 1) ⊕ Fin m) → ((Fin m ⊕ Fin 1) ⊕ Fin m)
  | Sum.inl (Sum.inl i) => Sum.inr (Fin.rev i)
  | Sum.inl (Sum.inr z) => Sum.inl (Sum.inr z)
  | Sum.inr j => Sum.inl (Sum.inl (Fin.rev j))

theorem Jo_eq_mate (a b : (Fin m ⊕ Fin 1) ⊕ Fin m) :
    Jo σ (Qo K (Fin m)) (Xo (Jm K m)) a b = if b = mateO m a then 1 else 0 := by
  rcases a with (i | z) | i <;> rcases b with (j | z') | j
  · simp [mateO, Jo_ee]
  · simp [mateO, Jo_em]
  · rw [Jo_ef, jm_eq]; simp [mateO]
  · simp [mateO, Jo_me]
  · rw [Jo_mm]; simp [mateO, Subsingleton.elim z' z]
  · simp [mateO, Jo_mf]
  · rw [Jo_fe, jm_eq]; simp [mateO]
  · simp [mateO, Jo_fm]
  · simp [mateO, Jo_ff]

theorem mateO_tau (e0 : Fin m) (a : (Fin m ⊕ Fin 1) ⊕ Fin m) :
    mateO m (tauO e0 a) = tauO e0 (mateO m a) := by
  rcases a with (i | z) | j
  · by_cases hi : i = e0
    · subst hi; rw [tauO_e0, mateO, mateO, Fin.rev_rev, tauO_el]
    · rw [tauO_ne_inl _ _ hi, mateO, tauO_ne_inr]
      intro h; apply hi; simpa using h
  · rw [tauO_mid, mateO, tauO_mid]
  · by_cases hj : j = Fin.rev e0
    · subst hj; rw [tauO_el, mateO, mateO, Fin.rev_rev, tauO_e0]
    · rw [tauO_ne_inr _ _ hj, mateO, tauO_ne_inl]
      intro h; apply hj; rw [← h, Fin.rev_rev]

theorem Jo_tau (e0 : Fin m) (a b : (Fin m ⊕ Fin 1) ⊕ Fin m) :
    Jo σ (Qo K (Fin m)) (Xo (Jm K m)) (tauO e0 a) (tauO e0 b) =
      Jo σ (Qo K (Fin m)) (Xo (Jm K m)) a b := by
  rw [Jo_eq_mate, Jo_eq_mate, mateO_tau]
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-- the transposition as an element of `GL_{m+1+m}` -/
@[expose] def SgO (e0 : Fin m) : GL (Fin (m + 1 + m)) K :=
  ⟨(rrO K m).symm (SbO K e0), (rrO K m).symm (SbO K e0),
    by rw [← map_mul, SbO_mul_self, map_one], by rw [← map_mul, SbO_mul_self, map_one]⟩

theorem rr_SgO (e0 : Fin m) :
    rrO K m ((SgO e0 : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
      SbO K e0 := by
  simp [SgO]

theorem SgO_inv (e0 : Fin m) : (SgO e0 : GL (Fin (m + 1 + m)) K)⁻¹ = SgO e0 := rfl

theorem SgO_mem_Un (hσ : ∀ x, σ (σ x) = x) (e0 : Fin m) :
    (SgO e0 : GL (Fin (m + 1 + m)) K) ∈ Un σ (m + 1 + m) := by
  rw [memO_Un_iff, rr_SgO, adjM_SbO]
  ext a b
  exact (perm_conj (K := K) (tauO e0) (tauO_sq e0) _ a b).trans (Jo_tau e0 a b)

theorem det_SgO (e0 : Fin m) :
    ((SgO e0 : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K).det = -1 := by
  rw [← det_rrO, rr_SgO, det_SbO]

end CFSG.LeanEval.Ore.SUn.Cell
