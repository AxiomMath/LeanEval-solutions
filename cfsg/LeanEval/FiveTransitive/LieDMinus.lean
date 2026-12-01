module

public import LeanEval.FiveTransitive.LieDPlus

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.BV

open QuadraticMap Matrix CFSG.LieType.Universal.Spin

variable {K : Type} [Field K] {m : ℕ}

/-- Plane index set for `PΩ⁻`: `2 + (m+1)` hyperbolic planes. -/
abbrev TM (m : ℕ) := Fin 2 ⊕ Fin (m + 1)

/-- `V2 K W_D → K^{TM ⊕ TM ⊕ Fin 2}`. -/
@[expose] def PhiM (b : K) (x : V2 K (WD K (m + 1))) : TM m ⊕ TM m ⊕ Fin 2 → K :=
  Sum.elim (Sum.elim (fun a : Fin 2 => x.1 a) (fun j : Fin (m + 1) => x.2.1.1 (Sum.inl j)))
    (Sum.elim (Sum.elim (fun a : Fin 2 => x.2.2 a)
      (fun j : Fin (m + 1) => x.2.1.1 (Sum.inr (Sum.inl j))))
      (fun i : Fin 2 => if i = 0 then x.2.1.1 (Sum.inr (Sum.inr ())) - (2 : K)⁻¹ * b * x.2.1.2
        else x.2.1.2))

/-- Inverse of `PhiM`. -/
@[expose] def PsiM (b : K) (v : TM m ⊕ TM m ⊕ Fin 2 → K) : V2 K (WD K (m + 1)) :=
  ((fun a : Fin 2 => v (Sum.inl (Sum.inl a))),
   (((fun y : Fin (m + 1) ⊕ Fin (m + 1) ⊕ Unit =>
      Sum.elim (fun j : Fin (m + 1) => v (Sum.inl (Sum.inr j)))
        (Sum.elim (fun j : Fin (m + 1) => v (Sum.inr (Sum.inl (Sum.inr j))))
          (fun _ : Unit => v (Sum.inr (Sum.inr 0)) + (2 : K)⁻¹ * b * v (Sum.inr (Sum.inr 1)))) y) :
        WW K (m + 1)),
    v (Sum.inr (Sum.inr 1))),
   (fun a : Fin 2 => v (Sum.inr (Sum.inl (Sum.inl a)))))

theorem PsiM_PhiM (b : K) (x : V2 K (WD K (m + 1))) : PsiM b (PhiM b x) = x := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · funext a; simp [PsiM, PhiM]
  · funext y
    rcases y with j | j | u
    · simp [PsiM, PhiM]
    · simp [PsiM, PhiM]
    · cases u; simp [PsiM, PhiM]
  · simp [PsiM, PhiM]
  · funext a; simp [PsiM, PhiM]

theorem PhiM_PsiM (b : K) (v : TM m ⊕ TM m ⊕ Fin 2 → K) : PhiM b (PsiM (m := m) b v) = v := by
  funext i
  rcases i with (a | j) | ((a | j) | i)
  · simp [PsiM, PhiM]
  · simp [PsiM, PhiM]
  · simp [PsiM, PhiM]
  · simp [PsiM, PhiM]
  · fin_cases i <;> simp [PsiM, PhiM]

/-- The linear identification `V2 K W_D ≃ K^{TM ⊕ TM ⊕ Fin 2}`. -/
@[expose] noncomputable def PhiMEquiv (b : K) :
    V2 K (WD K (m + 1)) ≃ₗ[K] (TM m ⊕ TM m ⊕ Fin 2 → K) where
  toFun := PhiM b
  invFun := PsiM b
  left_inv := PsiM_PhiM b
  right_inv := PhiM_PsiM b
  map_add' x y := by
    funext i
    rcases i with (a | j) | ((a | j) | i)
    · simp [PhiM]
    · simp [PhiM]
    · simp [PhiM]
    · simp [PhiM]
    · fin_cases i <;> simp [PhiM] <;> ring
  map_smul' c x := by
    funext i
    rcases i with (a | j) | ((a | j) | i)
    · simp [PhiM]
    · simp [PhiM]
    · simp [PhiM]
    · simp [PhiM]
    · fin_cases i <;> simp [PhiM] <;> ring

/-- The coefficient `a = c - (b/2)²` of the anisotropic part. -/
@[expose] def aM (b c : K) : K := c - ((2 : K)⁻¹ * b) ^ 2

theorem sum_PhiM (h2 : (2 : K) ≠ 0) (b c : K) (x : V2 K (WD K (m + 1))) :
    (∑ t : TM m, PhiM b x (Sum.inl t) * PhiM b x (Sum.inr (Sum.inl t))) +
      PhiM b x (Sum.inr (Sum.inr 0)) ^ 2 + b * PhiM b x (Sum.inr (Sum.inr 0)) * PhiM b x (Sum.inr (Sum.inr 1)) +
      c * PhiM b x (Sum.inr (Sum.inr 1)) ^ 2 = Qv (quadD (aM b c) (m + 1)) x := by
  rw [Qv, quadD_apply, quadOdd_apply]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, PhiM, Sum.elim_inl, Sum.elim_inr, aM]
  simp
  field_simp
  ring

/-- Enumeration of the plane index set. -/
noncomputable def sigM (m : ℕ) : Fin (m + 4 - 1) ≃ TM m :=
  Fintype.equivOfCardEq (by simp [TM]; omega)

/-- The identification `V2 K W_D ≃ K^{Fin (m+3) ⊕ Fin (m+3) ⊕ Fin 2}` (minus type). -/
@[expose] noncomputable def PhiMinus (b : K) :
    V2 K (WD K (m + 1)) ≃ₗ[K] (Fin (m + 4 - 1) ⊕ Fin (m + 4 - 1) ⊕ Fin 2 → K) :=
  (PhiMEquiv b).trans (LinearEquiv.funCongrLeft K K
    (Equiv.sumCongr (sigM m) (Equiv.sumCongr (sigM m) (Equiv.refl (Fin 2)))))

theorem quadMinus_PhiMinus (h2 : (2 : K) ≠ 0) (b c : K) (x : V2 K (WD K (m + 1))) :
    quadMinus (m + 4) K b c (PhiMinus b x) = Qv (quadD (aM b c) (m + 1)) x := by
  rw [quadMinus_apply, ← sum_PhiM h2 b c x]
  have h : ∀ i : Fin (m + 4 - 1), PhiMinus b x (Sum.inl i) * PhiMinus b x (Sum.inr (Sum.inl i)) =
      PhiM b x (Sum.inl (sigM m i)) * PhiM b x (Sum.inr (Sum.inl (sigM m i))) := fun i => rfl
  simp only [h]
  rw [Equiv.sum_comp (sigM m) (fun t => PhiM b x (Sum.inl t) * PhiM b x (Sum.inr (Sum.inl t)))]
  rfl

end CFSG.Applications.LeanEval.FiveTransitive.BV

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Open BV CFSG.LieType.Universal.Spin

/-- **(b) for `PΩ⁻(2r, Q)`, `Q` odd, `r = m+4`:** every proper subgroup has index at least
`(Q+1)·Q^(2r-4)`. -/
theorem index_pOmegaMinus_odd {G : Type} [Group G] [Finite G] {m p f : ℕ}
    (hG : StatedClassicalModel G .POmegaMinus (m + 4) p f) (hp2 : p ≠ 2) (H : Subgroup G)
    (hH : H ≠ ⊤) : (p ^ f + 1) * (p ^ f) ^ (2 * m + 4) ≤ H.index := by
  classical
  have hsimple : IsSimpleGroup G := CFSG.Open.StatedAPI.isSimpleGroup_of_statedClassicalModel hG
  obtain ⟨hadm, K, _, hfin, hK, b, c, hbc, ⟨e⟩⟩ := hG
  have hp := hadm.1
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_card' hp hadm.2.1 hK hp2
  letI : Fintype K := Fintype.ofFinite K
  have hodd : Odd (Nat.card K) := by rw [hK]; exact (hp.odd_of_ne_two hp2).pow
  have ha : aM b c ≠ 0 := by
    intro h
    apply hbc (-((2 : K)⁻¹ * b))
    unfold aM at h
    have : c = ((2 : K)⁻¹ * b) ^ 2 := by linear_combination h
    rw [this]
    field_simp
    ring
  have hq2 : 2 ≤ Nat.card K := by
    have := Finite.one_lt_card (α := K); omega
  have hW : Nat.card K ≤ Nat.card (WD K (m + 1)) := by
    rw [card_WD]
    calc Nat.card K = Nat.card K ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have key := index_lower_of_phi hsimple hodd h2 (quadMinus (m + 4) K b c)
    (StatedQuadMinus (m + 4) K b c) (coe_quadMinus (m + 4) K b c) e (quadD (aM b c) (m + 1))
    (odd_hnd' h2 ha) (leviD h2 ha m) (PhiMinus b) (quadMinus_PhiMinus h2 b c) hW H hH
  rw [card_WD, hK] at key
  exact key

end CFSG.Applications.LeanEval.FiveTransitive
