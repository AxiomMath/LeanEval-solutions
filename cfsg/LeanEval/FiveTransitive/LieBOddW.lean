module

public import LeanEval.FiveTransitive.LieBHeis
public import CFSG.LieType.Universal.Spin.Forms
public import Mathlib.Tactic.FinCases

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.BV

open QuadraticMap Matrix CFSG.LieType.Universal.Spin CFSG.Applications.LeanEval.FiveTransitive.SL2

variable {K : Type} [Field K] {m : ℕ}

/-- The odd orthogonal space `W` of rank `m`. -/
abbrev WW (K : Type) [Field K] (m : ℕ) := Fin m ⊕ Fin m ⊕ Unit → K

/-- The `3×3` matrix of the adjoint action of `γ ∈ SL₂` on the coordinates `(e, f, z)`. -/
@[expose] def Mad (γ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![(γ : Matrix (Fin 2) (Fin 2) K) 0 0 ^ 2, -(γ : Matrix (Fin 2) (Fin 2) K) 0 1 ^ 2,
      -2 * (γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (γ : Matrix (Fin 2) (Fin 2) K) 0 1],
    ![-(γ : Matrix (Fin 2) (Fin 2) K) 1 0 ^ 2, (γ : Matrix (Fin 2) (Fin 2) K) 1 1 ^ 2,
      2 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0 * (γ : Matrix (Fin 2) (Fin 2) K) 1 1],
    ![-(γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0,
      (γ : Matrix (Fin 2) (Fin 2) K) 0 1 * (γ : Matrix (Fin 2) (Fin 2) K) 1 1,
      (γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (γ : Matrix (Fin 2) (Fin 2) K) 1 1 +
        (γ : Matrix (Fin 2) (Fin 2) K) 0 1 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0]]

theorem Mad_mul (γ γ' : Matrix.SpecialLinearGroup (Fin 2) K) : Mad (γ * γ') = Mad γ * Mad γ' := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mad, Matrix.mul_apply, Fin.sum_univ_three, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem Mad_one : Mad (1 : Matrix.SpecialLinearGroup (Fin 2) K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Mad, Matrix.one_apply]

/-- The triple of coordinates `(e_j, f_j, z)`. -/
@[expose] def vtrip (j : Fin m) (w : WW K m) : Fin 3 → K :=
  ![w (Sum.inl j), w (Sum.inr (Sum.inl j)), w (Sum.inr (Sum.inr ()))]

/-- The adjoint action of `γ` on the coordinates `(e_j, f_j, z)`, identity elsewhere. -/
@[expose] noncomputable def psiMap (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    WW K m →ₗ[K] WW K m where
  toFun w := fun i =>
    if i = Sum.inl j then (Mad γ *ᵥ vtrip j w) 0
    else if i = Sum.inr (Sum.inl j) then (Mad γ *ᵥ vtrip j w) 1
    else if i = Sum.inr (Sum.inr ()) then (Mad γ *ᵥ vtrip j w) 2
    else w i
  map_add' w w' := by
    funext i
    have h : vtrip j (w + w') = vtrip j w + vtrip j w' := by
      funext k; fin_cases k <;> simp [vtrip]
    simp only [Pi.add_apply, h, Matrix.mulVec_add]
    split_ifs <;> simp
  map_smul' c w := by
    funext i
    have h : vtrip j (c • w) = c • vtrip j w := by
      funext k; fin_cases k <;> simp [vtrip]
    simp only [Pi.smul_apply, h, Matrix.mulVec_smul, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

theorem psiMap_apply (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : WW K m) :
    psiMap j γ w = fun i =>
    if i = Sum.inl j then (Mad γ *ᵥ vtrip j w) 0
    else if i = Sum.inr (Sum.inl j) then (Mad γ *ᵥ vtrip j w) 1
    else if i = Sum.inr (Sum.inr ()) then (Mad γ *ᵥ vtrip j w) 2
    else w i := rfl

theorem vtrip_psiMap (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : WW K m) :
    vtrip j (psiMap j γ w) = Mad γ *ᵥ vtrip j w := by
  funext k
  fin_cases k <;> simp [vtrip, psiMap_apply]

theorem psiMap_mul (j : Fin m) (γ γ' : Matrix.SpecialLinearGroup (Fin 2) K) :
    (psiMap j γ).comp (psiMap j γ') = psiMap j (γ * γ') := by
  apply LinearMap.ext
  intro w
  funext i
  rw [LinearMap.comp_apply, psiMap_apply j γ (psiMap j γ' w), vtrip_psiMap, Matrix.mulVec_mulVec,
    ← Mad_mul, psiMap_apply j (γ * γ') w]
  by_cases h1 : i = Sum.inl j
  · simp [h1]
  by_cases h2 : i = Sum.inr (Sum.inl j)
  · simp [h2]
  by_cases h3 : i = Sum.inr (Sum.inr ())
  · simp [h3]
  simp [h1, h2, h3, psiMap_apply]

theorem psiMap_one (j : Fin m) : psiMap j (1 : Matrix.SpecialLinearGroup (Fin 2) K) = LinearMap.id := by
  apply LinearMap.ext
  intro w
  funext i
  rw [psiMap_apply]
  by_cases h1 : i = Sum.inl j
  · simp [h1, Mad_one, vtrip]
  by_cases h2 : i = Sum.inr (Sum.inl j)
  · simp [h2, Mad_one, vtrip]
  by_cases h3 : i = Sum.inr (Sum.inr ())
  · simp [h3, Mad_one, vtrip]
  simp [h1, h2, h3]

/-- The adjoint action as a linear automorphism. -/
@[expose] noncomputable def psiEquiv (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    WW K m ≃ₗ[K] WW K m :=
  LinearEquiv.ofLinear (psiMap j γ) (psiMap j γ⁻¹)
    (by rw [psiMap_mul, mul_inv_cancel, psiMap_one])
    (by rw [psiMap_mul, inv_mul_cancel, psiMap_one])

theorem psiEquiv_apply (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : WW K m) :
    psiEquiv j γ w = psiMap j γ w := rfl

/-- `ψ_j : SL₂ →* Aut(W)`. -/
@[expose] noncomputable def psiHom (j : Fin m) :
    Matrix.SpecialLinearGroup (Fin 2) K →* (WW K m ≃ₗ[K] WW K m) where
  toFun γ := psiEquiv j γ
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    exact psiMap_one j
  map_mul' a b := by
    apply LinearEquiv.toLinearMap_injective
    exact (psiMap_mul j a b).symm

theorem psiHom_apply (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : WW K m) :
    psiHom j γ w = psiMap j γ w := rfl

theorem quadOdd_psiMap (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : WW K m) :
    quadOdd m K (psiMap j γ w) = quadOdd m K w := by
  have hdet : (γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (γ : Matrix (Fin 2) (Fin 2) K) 1 1 -
      (γ : Matrix (Fin 2) (Fin 2) K) 0 1 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact this
  set e := w (Sum.inl j)
  set f := w (Sum.inr (Sum.inl j))
  set z := w (Sum.inr (Sum.inr ()))
  have hF : ∀ i : Fin m, (psiMap j γ w) (Sum.inl i) * (psiMap j γ w) (Sum.inr (Sum.inl i)) =
      w (Sum.inl i) * w (Sum.inr (Sum.inl i)) +
        (if i = j then (Mad γ *ᵥ vtrip j w) 0 * (Mad γ *ᵥ vtrip j w) 1 - e * f else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp [psiMap_apply, e, f]
    · have h1 : (Sum.inl i : Fin m ⊕ Fin m ⊕ Unit) ≠ Sum.inl j := by simpa using hij
      have h2 : (Sum.inl i : Fin m ⊕ Fin m ⊕ Unit) ≠ Sum.inr (Sum.inl j) := by simp
      have h3 : (Sum.inl i : Fin m ⊕ Fin m ⊕ Unit) ≠ Sum.inr (Sum.inr ()) := by simp
      have h4 : (Sum.inr (Sum.inl i) : Fin m ⊕ Fin m ⊕ Unit) ≠ Sum.inl j := by simp
      have h5 : (Sum.inr (Sum.inl i) : Fin m ⊕ Fin m ⊕ Unit) ≠ Sum.inr (Sum.inl j) := by simpa using hij
      have h6 : (Sum.inr (Sum.inl i) : Fin m ⊕ Fin m ⊕ Unit) ≠ Sum.inr (Sum.inr ()) := by simp
      simp [psiMap_apply, h1, h2, h3, h4, h5, h6, hij]
  rw [quadOdd_apply, quadOdd_apply]
  simp only [hF, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hz : (psiMap j γ w) (Sum.inr (Sum.inr ())) = (Mad γ *ᵥ vtrip j w) 2 := by
    simp [psiMap_apply]
  rw [hz]
  simp only [Mad, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vtrip, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination (((γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (γ : Matrix (Fin 2) (Fin 2) K) 1 1 -
    (γ : Matrix (Fin 2) (Fin 2) K) 0 1 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0 + 1) *
    (w (Sum.inl j) * w (Sum.inr (Sum.inl j)) + w (Sum.inr (Sum.inr ())) ^ 2)) * hdet

/-- Negation of the coordinates `e_j`, `f_j`. -/
@[expose] noncomputable def dMap (j : Fin m) : WW K m →ₗ[K] WW K m where
  toFun w := fun i => if i = Sum.inl j ∨ i = Sum.inr (Sum.inl j) then -w i else w i
  map_add' w w' := by
    funext i; by_cases h : i = Sum.inl j ∨ i = Sum.inr (Sum.inl j) <;> simp [h, add_comm]
  map_smul' c w := by
    funext i; by_cases h : i = Sum.inl j ∨ i = Sum.inr (Sum.inl j) <;> simp [h]

theorem dMap_apply (j : Fin m) (w : WW K m) (i : Fin m ⊕ Fin m ⊕ Unit) :
    dMap j w i = if i = Sum.inl j ∨ i = Sum.inr (Sum.inl j) then -w i else w i := rfl

theorem dMap_dMap (j : Fin m) (w : WW K m) : dMap j (dMap j w) = w := by
  funext i
  by_cases h : i = Sum.inl j ∨ i = Sum.inr (Sum.inl j) <;> simp [dMap_apply, h]

/-- The involution negating `e_j`, `f_j`. -/
@[expose] noncomputable def dEquiv (j : Fin m) : WW K m ≃ₗ[K] WW K m :=
  LinearEquiv.ofLinear (dMap j) (dMap j)
    (LinearMap.ext fun w => dMap_dMap j w) (LinearMap.ext fun w => dMap_dMap j w)

theorem dEquiv_inv (j : Fin m) : (dEquiv j : WW K m ≃ₗ[K] WW K m)⁻¹ = dEquiv j := by
  rw [inv_eq_iff_mul_eq_one]
  apply LinearEquiv.ext
  intro w
  exact dMap_dMap j w

theorem quadOdd_dMap (j : Fin m) (w : WW K m) : quadOdd m K (dMap j w) = quadOdd m K w := by
  rw [quadOdd_apply, quadOdd_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : i = j
    · subst h; simp [dMap_apply]
    · have h1 : (Sum.inl i : Fin m ⊕ Fin m ⊕ Unit) ≠ Sum.inl j := by simpa using h
      have h2 : (Sum.inl i : Fin m ⊕ Fin m ⊕ Unit) ≠ Sum.inr (Sum.inl j) := by simp
      have h3 : (Sum.inr (Sum.inl i) : Fin m ⊕ Fin m ⊕ Unit) ≠ Sum.inl j := by simp
      have h4 : (Sum.inr (Sum.inl i) : Fin m ⊕ Fin m ⊕ Unit) ≠ Sum.inr (Sum.inl j) := by simpa using h
      simp [dMap_apply, h1, h2, h3, h4]

theorem psiMap_e (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : WW K m) :
    psiMap j γ w (Sum.inl j) = (Mad γ *ᵥ vtrip j w) 0 := by simp [psiMap_apply]

theorem psiMap_f (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : WW K m) :
    psiMap j γ w (Sum.inr (Sum.inl j)) = (Mad γ *ᵥ vtrip j w) 1 := by simp [psiMap_apply]

theorem psiMap_z (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : WW K m) :
    psiMap j γ w (Sum.inr (Sum.inr ())) = (Mad γ *ᵥ vtrip j w) 2 := by simp [psiMap_apply]

theorem psiMap_other (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : WW K m)
    (i : Fin m ⊕ Fin m ⊕ Unit) (h1 : i ≠ Sum.inl j) (h2 : i ≠ Sum.inr (Sum.inl j))
    (h3 : i ≠ Sum.inr (Sum.inr ())) : psiMap j γ w i = w i := by simp [psiMap_apply, h1, h2, h3]

theorem Mad_tU_mulVec (c : K) (v : Fin 3 → K) :
    Mad (tU c) *ᵥ v = ![v 0 - c ^ 2 * v 1 - 2 * c * v 2, v 1, c * v 1 + v 2] := by
  funext k
  fin_cases k <;> simp [Mad, tU, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem Mad_tL_mulVec (c : K) (v : Fin 3 → K) :
    Mad (tL c) *ᵥ v = ![v 0, - c ^ 2 * v 0 + v 1 + 2 * c * v 2, - c * v 0 + v 2] := by
  funext k
  fin_cases k <;> simp [Mad, tL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem dEquiv_conj_tU (j : Fin m) (c : K) :
    (dEquiv j : WW K m ≃ₗ[K] WW K m) * psiHom j (tU c) * (dEquiv j)⁻¹ = psiHom j (tU (-c)) := by
  rw [dEquiv_inv]
  apply LinearEquiv.ext
  intro w
  show dMap j (psiMap j (tU c) (dMap j w)) = psiMap j (tU (-c)) w
  funext i
  by_cases h1 : i = Sum.inl j
  · subst h1
    simp [dMap_apply, psiMap_e, Mad_tU_mulVec, vtrip] <;> ring
  by_cases h2 : i = Sum.inr (Sum.inl j)
  · subst h2
    simp [dMap_apply, psiMap_f, Mad_tU_mulVec, vtrip]
  by_cases h3 : i = Sum.inr (Sum.inr ())
  · subst h3
    simp [dMap_apply, psiMap_z, Mad_tU_mulVec, vtrip] <;> ring
  simp [dMap_apply, psiMap_other j _ _ i h1 h2 h3, h1, h2]

theorem dEquiv_conj_tL (j : Fin m) (c : K) :
    (dEquiv j : WW K m ≃ₗ[K] WW K m) * psiHom j (tL c) * (dEquiv j)⁻¹ = psiHom j (tL (-c)) := by
  rw [dEquiv_inv]
  apply LinearEquiv.ext
  intro w
  show dMap j (psiMap j (tL c) (dMap j w)) = psiMap j (tL (-c)) w
  funext i
  by_cases h1 : i = Sum.inl j
  · subst h1
    simp [dMap_apply, psiMap_e, Mad_tL_mulVec, vtrip]
  by_cases h2 : i = Sum.inr (Sum.inl j)
  · subst h2
    simp [dMap_apply, psiMap_f, Mad_tL_mulVec, vtrip] <;> ring
  by_cases h3 : i = Sum.inr (Sum.inr ())
  · subst h3
    simp [dMap_apply, psiMap_z, Mad_tL_mulVec, vtrip] <;> ring
  simp [dMap_apply, psiMap_other j _ _ i h1 h2 h3, h1, h2]

section Irr

/-- `e_j`. -/
@[expose] def ev (j : Fin m) : WW K m := Pi.single (Sum.inl j) 1

/-- `f_j`. -/
@[expose] def fv (j : Fin m) : WW K m := Pi.single (Sum.inr (Sum.inl j)) 1

/-- `z`. -/
@[expose] def zv : WW K m := Pi.single (Sum.inr (Sum.inr ())) 1

theorem psiHom_tU_sub (j : Fin m) (t : K) (w : WW K m) :
    psiHom j (tU t) w - w = (-(t ^ 2) * w (Sum.inr (Sum.inl j)) - 2 * t * w (Sum.inr (Sum.inr ()))) • ev j +
      (t * w (Sum.inr (Sum.inl j))) • (zv : WW K m) := by
  funext i
  by_cases h1 : i = Sum.inl j
  · subst h1
    simp [psiHom_apply, psiMap_e, Mad_tU_mulVec, vtrip, ev, zv, Pi.single_apply]; ring
  by_cases h2 : i = Sum.inr (Sum.inl j)
  · subst h2
    simp [psiHom_apply, psiMap_f, Mad_tU_mulVec, vtrip, ev, zv, Pi.single_apply]
  by_cases h3 : i = Sum.inr (Sum.inr ())
  · subst h3
    simp [psiHom_apply, psiMap_z, Mad_tU_mulVec, vtrip, ev, zv, Pi.single_apply]
  simp [psiHom_apply, psiMap_other j _ _ i h1 h2 h3, ev, zv, Pi.single_apply, h1, h3]

theorem psiHom_tL_sub (j : Fin m) (t : K) (w : WW K m) :
    psiHom j (tL t) w - w = (-(t ^ 2) * w (Sum.inl j) + 2 * t * w (Sum.inr (Sum.inr ()))) • fv j +
      (-t * w (Sum.inl j)) • (zv : WW K m) := by
  funext i
  by_cases h1 : i = Sum.inl j
  · subst h1
    simp [psiHom_apply, psiMap_e, Mad_tL_mulVec, vtrip, fv, zv, Pi.single_apply]
  by_cases h2 : i = Sum.inr (Sum.inl j)
  · subst h2
    simp [psiHom_apply, psiMap_f, Mad_tL_mulVec, vtrip, fv, zv, Pi.single_apply]; ring
  by_cases h3 : i = Sum.inr (Sum.inr ())
  · subst h3
    simp [psiHom_apply, psiMap_z, Mad_tL_mulVec, vtrip, fv, zv, Pi.single_apply]
  simp [psiHom_apply, psiMap_other j _ _ i h1 h2 h3, fv, zv, Pi.single_apply, h2, h3]

variable (hK : (2 : K) ≠ 0) (S : Submodule K (WW K m))
  (hS : ∀ (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K), ∀ w ∈ S, psiHom j γ w ∈ S)

include hK hS in
theorem ev_mem_of_f (j : Fin m) {w : WW K m} (hw : w ∈ S) (hf : w (Sum.inr (Sum.inl j)) ≠ 0) :
    (ev j : WW K m) ∈ S := by
  have d1 := S.sub_mem (hS j (tU 1) w hw) hw
  have d2 := S.sub_mem (hS j (tU (-1)) w hw) hw
  rw [psiHom_tU_sub] at d1 d2
  have := S.add_mem d1 d2
  have e : (-(1 : K) ^ 2 * w (Sum.inr (Sum.inl j)) - 2 * 1 * w (Sum.inr (Sum.inr ()))) • (ev j : WW K m) +
      (1 * w (Sum.inr (Sum.inl j))) • (zv : WW K m) +
      ((-(-1 : K) ^ 2 * w (Sum.inr (Sum.inl j)) - 2 * (-1) * w (Sum.inr (Sum.inr ()))) • (ev j : WW K m) +
      (-1 * w (Sum.inr (Sum.inl j))) • (zv : WW K m)) =
      (-2 * w (Sum.inr (Sum.inl j))) • (ev j : WW K m) := by module
  rw [e] at this
  have hc : (-2 * w (Sum.inr (Sum.inl j))) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hK) hf
  exact (Submodule.smul_mem_iff S hc).mp this

include hK hS in
theorem fv_mem_of_e (j : Fin m) {w : WW K m} (hw : w ∈ S) (he : w (Sum.inl j) ≠ 0) :
    (fv j : WW K m) ∈ S := by
  have d1 := S.sub_mem (hS j (tL 1) w hw) hw
  have d2 := S.sub_mem (hS j (tL (-1)) w hw) hw
  rw [psiHom_tL_sub] at d1 d2
  have := S.add_mem d1 d2
  have e : (-(1 : K) ^ 2 * w (Sum.inl j) + 2 * 1 * w (Sum.inr (Sum.inr ()))) • (fv j : WW K m) +
      (-1 * w (Sum.inl j)) • (zv : WW K m) +
      ((-(-1 : K) ^ 2 * w (Sum.inl j) + 2 * (-1) * w (Sum.inr (Sum.inr ()))) • (fv j : WW K m) +
      (-(-1) * w (Sum.inl j)) • (zv : WW K m)) =
      (-2 * w (Sum.inl j)) • (fv j : WW K m) := by module
  rw [e] at this
  have hc : (-2 * w (Sum.inl j)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hK) he
  exact (Submodule.smul_mem_iff S hc).mp this

theorem ev_apply_self (j : Fin m) : (ev j : WW K m) (Sum.inl j) = 1 := by simp [ev]
theorem fv_apply_self (j : Fin m) : (fv j : WW K m) (Sum.inr (Sum.inl j)) = 1 := by simp [fv]

include hK hS in
theorem zv_mem_of_ev (j : Fin m) (hev : (ev j : WW K m) ∈ S) : (zv : WW K m) ∈ S := by
  have hfv : (fv j : WW K m) ∈ S := fv_mem_of_e hK S hS j hev (by rw [ev_apply_self]; exact one_ne_zero)
  have d := S.sub_mem (hS j (tL 1) _ hev) hev
  rw [psiHom_tL_sub] at d
  have e : (-(1 : K) ^ 2 * (ev j : WW K m) (Sum.inl j) + 2 * 1 * (ev j : WW K m) (Sum.inr (Sum.inr ()))) •
      (fv j : WW K m) + (-1 * (ev j : WW K m) (Sum.inl j)) • (zv : WW K m) =
      (-1 : K) • (fv j : WW K m) + (-1 : K) • (zv : WW K m) := by
    simp [ev]
  rw [e] at d
  have := S.sub_mem d (S.smul_mem (-1 : K) hfv)
  have e2 : (-1 : K) • (fv j : WW K m) + (-1 : K) • (zv : WW K m) - (-1 : K) • (fv j : WW K m) =
      (-1 : K) • (zv : WW K m) := by module
  rw [e2] at this
  have := S.smul_mem (-1 : K) this
  simpa using this

include hK hS in
theorem zv_mem_of_fv (j : Fin m) (hfv : (fv j : WW K m) ∈ S) : (zv : WW K m) ∈ S := by
  have hev : (ev j : WW K m) ∈ S := ev_mem_of_f hK S hS j hfv (by rw [fv_apply_self]; exact one_ne_zero)
  have d := S.sub_mem (hS j (tU 1) _ hfv) hfv
  rw [psiHom_tU_sub] at d
  have e : (-(1 : K) ^ 2 * (fv j : WW K m) (Sum.inr (Sum.inl j)) - 2 * 1 * (fv j : WW K m) (Sum.inr (Sum.inr ()))) •
      (ev j : WW K m) + (1 * (fv j : WW K m) (Sum.inr (Sum.inl j))) • (zv : WW K m) =
      (-1 : K) • (ev j : WW K m) + (1 : K) • (zv : WW K m) := by
    simp [fv]
  rw [e] at d
  have := S.sub_mem d (S.smul_mem (-1 : K) hev)
  have e2 : (-1 : K) • (ev j : WW K m) + (1 : K) • (zv : WW K m) - (-1 : K) • (ev j : WW K m) =
      (1 : K) • (zv : WW K m) := by module
  rw [e2] at this
  simpa using this

include hK hS in
theorem all_mem_of_zv (hz : (zv : WW K m) ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hbasis : ∀ x : Fin m ⊕ Fin m ⊕ Unit, (Pi.single x 1 : WW K m) ∈ S := by
    rintro (i | i | u)
    · have d := S.sub_mem (hS i (tU 1) _ hz) hz
      rw [psiHom_tU_sub] at d
      have e : (-(1 : K) ^ 2 * (zv : WW K m) (Sum.inr (Sum.inl i)) - 2 * 1 * (zv : WW K m) (Sum.inr (Sum.inr ()))) •
          (ev i : WW K m) + (1 * (zv : WW K m) (Sum.inr (Sum.inl i))) • (zv : WW K m) =
          (-2 : K) • (ev i : WW K m) := by
        simp [zv]
      rw [e] at d
      exact (Submodule.smul_mem_iff S (neg_ne_zero.mpr hK)).mp d
    · have d := S.sub_mem (hS i (tL 1) _ hz) hz
      rw [psiHom_tL_sub] at d
      have e : (-(1 : K) ^ 2 * (zv : WW K m) (Sum.inl i) + 2 * 1 * (zv : WW K m) (Sum.inr (Sum.inr ()))) •
          (fv i : WW K m) + (-1 * (zv : WW K m) (Sum.inl i)) • (zv : WW K m) =
          (2 : K) • (fv i : WW K m) := by
        simp [zv]
      rw [e] at d
      exact (Submodule.smul_mem_iff S hK).mp d
    · cases u; exact hz
  rw [pi_eq_sum_univ w]
  refine S.sum_mem fun x _ => S.smul_mem _ ?_
  have : (fun j => if x = j then (1 : K) else 0) = Pi.single x 1 := by
    funext j; simp [Pi.single_apply, eq_comm]
  rw [this]; exact hbasis x

include hK hS in
theorem odd_irr_core (hne : S ≠ ⊥) : S = ⊤ := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  apply all_mem_of_zv hK S hS
  by_cases hef : ∃ i : Fin m, w (Sum.inl i) ≠ 0 ∨ w (Sum.inr (Sum.inl i)) ≠ 0
  · obtain ⟨i, hi | hi⟩ := hef
    · exact zv_mem_of_fv hK S hS i (fv_mem_of_e hK S hS i hw hi)
    · exact zv_mem_of_ev hK S hS i (ev_mem_of_f hK S hS i hw hi)
  · push Not at hef
    have hz : w (Sum.inr (Sum.inr ())) ≠ 0 := by
      intro h0
      apply hw0
      funext x
      rcases x with i | i | u
      · exact (hef i).1
      · exact (hef i).2
      · cases u; exact h0
    have : w = w (Sum.inr (Sum.inr ())) • (zv : WW K m) := by
      funext x
      rcases x with i | i | u
      · simp [zv, (hef i).1]
      · simp [zv, (hef i).2]
      · cases u; simp [zv]
    rw [this] at hw
    exact (Submodule.smul_mem_iff S hz).mp hw

end Irr

/-- The Levi data for the odd orthogonal space `W = WW K m`. -/
@[expose] noncomputable def oddLeviData (hK : (2 : K) ≠ 0) (m : ℕ) : LeviData (quadOdd m K) m where
  ψ := psiHom
  ψ_iso := fun j γ w => quadOdd_psiMap j γ w
  d := dEquiv
  d_iso := fun j w => quadOdd_dMap j w
  d_conjU := fun j c => dEquiv_conj_tU j c
  d_conjL := fun j c => dEquiv_conj_tL j c
  irr := fun S hS => by
    by_cases h : S = ⊥
    · exact Or.inl h
    · exact Or.inr (odd_irr_core hK S hS h)

theorem odd_hnd (hK : (2 : K) ≠ 0) (m : ℕ) :
    ∀ w : WW K m, w ≠ 0 → ∃ w', polar (quadOdd m K) w w' ≠ 0 := by
  intro x hx
  by_contra h
  push Not at h
  exact hx ((nondegenerate_polarBilin_quadOdd m K hK).1 x (fun y => by simpa using h y))

end CFSG.Applications.LeanEval.FiveTransitive.BV
