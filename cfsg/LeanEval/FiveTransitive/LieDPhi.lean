module

public import LeanEval.FiveTransitive.LieDInst

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.BV

open QuadraticMap Matrix CFSG.LieType.Universal.Spin

variable {K : Type} [Field K] {m : ℕ}

/-- Plane index set for `PΩ⁺`: `2 + (m+1) + 1` hyperbolic planes. -/
abbrev TP (m : ℕ) := Fin 2 ⊕ Fin (m + 1) ⊕ Unit

section Plus

variable (h2 : (2 : K) ≠ 0)

/-- `V2 K W_D → K^{TP ⊕ TP}` for `a = -1`. -/
@[expose] def PhiP (x : V2 K (WD K (m + 1))) : TP m ⊕ TP m → K :=
  Sum.elim
    (Sum.elim (fun a : Fin 2 => x.1 a)
      (Sum.elim (fun j : Fin (m + 1) => x.2.1.1 (Sum.inl j))
        (fun _ => x.2.1.1 (Sum.inr (Sum.inr ())) + x.2.1.2)))
    (Sum.elim (fun a : Fin 2 => x.2.2 a)
      (Sum.elim (fun j : Fin (m + 1) => x.2.1.1 (Sum.inr (Sum.inl j)))
        (fun _ => x.2.1.1 (Sum.inr (Sum.inr ())) - x.2.1.2)))

/-- Inverse of `PhiP`. -/
@[expose] def PsiP (v : TP m ⊕ TP m → K) : V2 K (WD K (m + 1)) :=
  ((fun a : Fin 2 => v (Sum.inl (Sum.inl a))),
   (((fun y : Fin (m + 1) ⊕ Fin (m + 1) ⊕ Unit =>
      Sum.elim (fun j : Fin (m + 1) => v (Sum.inl (Sum.inr (Sum.inl j))))
        (Sum.elim (fun j : Fin (m + 1) => v (Sum.inr (Sum.inr (Sum.inl j))))
          (fun _ : Unit => (2 : K)⁻¹ * (v (Sum.inl (Sum.inr (Sum.inr ()))) +
            v (Sum.inr (Sum.inr (Sum.inr ())))))) y) : WW K (m + 1)),
    (2 : K)⁻¹ * (v (Sum.inl (Sum.inr (Sum.inr ()))) - v (Sum.inr (Sum.inr (Sum.inr ()))))),
   (fun a : Fin 2 => v (Sum.inr (Sum.inl a))))

theorem PsiP_PhiP (h2 : (2 : K) ≠ 0) (x : V2 K (WD K (m + 1))) : PsiP (PhiP x) = x := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · funext a; simp [PsiP, PhiP]
  · funext y
    rcases y with j | j | u
    · simp [PsiP, PhiP]
    · simp [PsiP, PhiP]
    · cases u; simp [PsiP, PhiP]; field_simp; ring
  · simp [PsiP, PhiP]; field_simp; ring
  · funext a; simp [PsiP, PhiP]

theorem PhiP_PsiP (h2 : (2 : K) ≠ 0) (v : TP m ⊕ TP m → K) : PhiP (PsiP (m := m) v) = v := by
  funext i
  rcases i with (a | j | u) | (a | j | u)
  · simp [PsiP, PhiP]
  · simp [PsiP, PhiP]
  · cases u; simp [PsiP, PhiP]; field_simp; ring
  · simp [PsiP, PhiP]
  · simp [PsiP, PhiP]
  · cases u; simp [PsiP, PhiP]; field_simp; ring

/-- The linear identification `V2 K W_D ≃ K^{TP ⊕ TP}`. -/
@[expose] noncomputable def PhiPEquiv (h2 : (2 : K) ≠ 0) :
    V2 K (WD K (m + 1)) ≃ₗ[K] (TP m ⊕ TP m → K) where
  toFun := PhiP
  invFun := PsiP
  left_inv := PsiP_PhiP h2
  right_inv := PhiP_PsiP h2
  map_add' x y := by
    funext i
    rcases i with (a | j | u) | (a | j | u) <;> simp [PhiP] <;> ring
  map_smul' c x := by
    funext i
    rcases i with (a | j | u) | (a | j | u) <;> simp [PhiP] <;> ring

theorem sum_PhiP (x : V2 K (WD K (m + 1))) :
    (∑ t : TP m, PhiP x (Sum.inl t) * PhiP x (Sum.inr t)) = Qv (quadD (-1 : K) (m + 1)) x := by
  rw [Qv, quadD_apply, quadOdd_apply]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_unique, PhiP, Sum.elim_inl,
    Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  ring

/-- Enumeration of the plane index set. -/
noncomputable def sigP (m : ℕ) : Fin (m + 4) ≃ TP m :=
  Fintype.equivOfCardEq (by simp [TP]; omega)

/-- The identification `V2 K W_D ≃ K^{Fin (m+4) ⊕ Fin (m+4)}` (plus type, `a = -1`). -/
@[expose] noncomputable def PhiPlus (h2 : (2 : K) ≠ 0) :
    V2 K (WD K (m + 1)) ≃ₗ[K] (Fin (m + 4) ⊕ Fin (m + 4) → K) :=
  (PhiPEquiv h2).trans (LinearEquiv.funCongrLeft K K (Equiv.sumCongr (sigP m) (sigP m)))

theorem PhiPlus_inl (h2 : (2 : K) ≠ 0) (x : V2 K (WD K (m + 1))) (i : Fin (m + 4)) :
    PhiPlus h2 x (Sum.inl i) = PhiP x (Sum.inl (sigP m i)) := rfl

theorem PhiPlus_inr (h2 : (2 : K) ≠ 0) (x : V2 K (WD K (m + 1))) (i : Fin (m + 4)) :
    PhiPlus h2 x (Sum.inr i) = PhiP x (Sum.inr (sigP m i)) := rfl

theorem quadPlus_PhiPlus (h2 : (2 : K) ≠ 0) (x : V2 K (WD K (m + 1))) :
    quadPlus (m + 4) K (PhiPlus h2 x) = Qv (quadD (-1 : K) (m + 1)) x := by
  rw [quadPlus_apply, ← sum_PhiP]
  simp only [PhiPlus_inl, PhiPlus_inr]
  exact Equiv.sum_comp (sigP m) (fun t => PhiP x (Sum.inl t) * PhiP x (Sum.inr t))

end Plus

end CFSG.Applications.LeanEval.FiveTransitive.BV
