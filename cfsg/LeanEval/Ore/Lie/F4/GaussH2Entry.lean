module

public import LeanEval.Ore.Lie.F4.GaussH2Defs
public import LeanEval.Ore.Lie.F4.GaussH2EntryAuxB
public import LeanEval.Ore.Lie.F4.GaussH2EntryAux

/-!
# H2′ W4: entry computations for the propagation step (`α_j + α_k` a root, `j ≠ k`).

All are finite matrix-entry computations in the root-module basis, using
`xOp/yOp` on basis vectors (`xOp_rootVec_neg_single'`, `ChevalleyWeyl`, `Ay/Ax` expansions) and the
grading lemma `Rad_raises` (GaussCoord.lean) for `q ∈ Rad k`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell CFSG.TauCetiBridge.Minuscule CFSG.LieType.Chevalley Polynomial

variable {τ : Tag} {K : Type} [Field K]

/-- Row `h_j` of `F_k` vanishes (`j ≠ k`). -/
theorem Fmat_row_h {j k : Fin τ.rank} (hjk : j ≠ k) (a : Fin (nLab τ)) :
    Fmat τ K k (idxH j) a = 0 := by
  obtain ⟨l, rfl⟩ := (posEquiv τ).surjective a
  unfold idxH eRow
  rw [Fmat_posEquiv]
  suffices h : (yOp τ ℤ[X] k X (Finsupp.single l 1) (Sum.inl j)).coeff 1 = 0 by simp [h]
  rcases l with j' | ⟨α, hα⟩
  · have : (Finsupp.single (Sum.inl j') 1 : RootModule τ ℤ[X]) = hVec τ ℤ[X] j' := rfl
    rw [this, yOp_hVec', Finsupp.add_apply, Finsupp.smul_apply, rootVec_inl, hVec]
    rw [Finsupp.single_apply]
    split_ifs <;> simp [Polynomial.coeff_one]
  · rw [← rootVec_eq_single ℤ[X] hα]
    by_cases h1 : α = -Pi.single k 1
    · subst h1; rw [yOp_rootVec_neg_single', rootVec_inl]; simp
    by_cases h2 : α = Pi.single k 1
    · subst h2
      have e : hVec τ ℤ[X] k (Sum.inl j) = 0 := by
        rw [hVec, Finsupp.single_apply, if_neg]
        intro h; exact hjk (Sum.inl_injective h).symm
      rw [yOp_rootVec_single', Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, rootVec_inl, rootVec_inl, e]
      simp
    · rw [yOp_rootVec_of_ne' _ k X hα h2 h1, Finsupp.finset_sum_apply]
      simp [Finsupp.smul_apply, rootVec_inl]

/-- Column `e_{-α_j}` of `F_k`: a single unit at `e_{-(α_j+α_k)}`, zero if not adjacent. -/
theorem Fmat_col_neg (hU : UnitStr τ K) {j k : Fin τ.rank} (hjk : j ≠ k) :
    (∀ (hadj : AdjRoot τ j k), ∃ N : K, N ≠ 0 ∧ ∀ a,
        Fmat τ K k a (idxNeg j) = if a = idxNegPair j k hadj then N else 0) ∧
    (¬ AdjRoot τ j k → ∀ a, Fmat τ K k a (idxNeg j) = 0) := by
  classical
  have hβ := isRoot_neg_single τ j
  have h1 : (-Pi.single j 1 : Fin τ.rank → ℤ) ≠ Pi.single k 1 := by
    intro h; have := congrFun h j; simp [Pi.single_apply, hjk] at this
  have h2 : (-Pi.single j 1 : Fin τ.rank → ℤ) ≠ -Pi.single k 1 := by
    intro h; have := congrFun h j; simp [Pi.single_apply, hjk] at this
  have key : ∀ a : Label τ, Fmat τ K k (posEquiv τ a) (idxNeg j) =
      if 1 ≤ stringDown τ k (-Pi.single j 1) ∧ ∃ h : IsRoot τ (-Pi.single j 1 - Pi.single k 1),
          a = Sum.inr ⟨-Pi.single j 1 - Pi.single k 1, h⟩
        then (((stringUp τ k (-Pi.single j 1) + 1 : ℕ) : ℤ) : K) else 0 := by
    intro a
    unfold idxNeg eCol
    rw [Fmat_posEquiv, ← rootVec_eq_single ℤ[X] hβ, coeff1_yOp_rootVec k hβ h1 h2]
    split_ifs <;> simp
  have hrt : (-Pi.single j 1 - Pi.single k 1 : Fin τ.rank → ℤ) =
      -(Pi.single j 1 + Pi.single k 1) := by abel
  refine ⟨fun hadj => ?_, fun hn a => ?_⟩
  · have hr : IsRoot τ (-Pi.single j 1 - Pi.single k 1) := by rw [hrt]; exact IsRoot.neg hadj
    have hsd : 1 ≤ stringDown τ k (-Pi.single j 1) := by
      obtain ⟨-, hint⟩ := isRoot_add_smul_single_iff hβ k h1 h2
      have := (hint (-1)).1 (by rw [neg_smul, one_smul, ← sub_eq_add_neg]; exact hr)
      omega
    refine ⟨(((stringUp τ k (-Pi.single j 1) + 1 : ℕ) : ℤ) : K), ?_, fun a => ?_⟩
    · have := hU.1 k (-Pi.single j 1) hβ h1 h2 hr
      simpa using this
    · obtain ⟨l, rfl⟩ := (posEquiv τ).surjective a
      rw [key]
      have : (∃ h : IsRoot τ (-Pi.single j 1 - Pi.single k 1),
          l = Sum.inr ⟨-Pi.single j 1 - Pi.single k 1, h⟩) ↔ posEquiv τ l = idxNegPair j k hadj := by
        unfold idxNegPair
        rw [(posEquiv τ).apply_eq_iff_eq]
        constructor
        · rintro ⟨h, rfl⟩; congr 2
        · intro e; exact ⟨hr, by rw [e]; congr 2; exact hrt.symm⟩
      simp only [hsd, true_and]
      exact if_congr this rfl rfl
  · obtain ⟨l, rfl⟩ := (posEquiv τ).surjective a
    rw [key, if_neg]
    rintro ⟨-, h, -⟩
    exact hn (by rw [hrt] at h; simpa [AdjRoot] using IsRoot.neg h)

/-- `F_{jk}` under conjugation by `x_j`: exactly affine in the parameter `a` with slope `N b_k`. -/
theorem Fjk_xconj (hU : UnitStr τ K) {j k : Fin τ.rank} (hjk : j ≠ k) (hadj : AdjRoot τ j k) :
    ∃ N : K, N ≠ 0 ∧ ∀ (U : ModGL τ K) (a s b : K), Coord τ K k U b →
      Fjk τ K j k (xUnit τ K j a * U * xUnit τ K j (-s)) = Fjk τ K j k U + a * N * b := by
  have hadj' : IsRoot τ (Pi.single j 1 + Pi.single k 1) := hadj
  refine ⟨_, N_ne_zero hU hjk hadj', fun U a s b hb => ?_⟩
  obtain ⟨q, hq, hUd⟩ := hb
  have h : (-(Pi.single j 1 + Pi.single k 1) + Pi.single j 1 : Fin τ.rank → ℤ) = -Pi.single k 1 := by
    rw [add_comm (Pi.single j 1)]; abel
  have e1 : (U : Module.End K (RootModule τ K))
      (Finsupp.single (Sum.inr ⟨-Pi.single k 1, isRoot_neg_single τ k⟩) 1) (Sum.inl j) = 0 := by
    rw [hUd]; exact U_Lk_h hjk hq b
  have e2 : (U : Module.End K (RootModule τ K))
      (Finsupp.single (Sum.inr ⟨-Pi.single k 1, isRoot_neg_single τ k⟩) 1)
      (Sum.inr ⟨-Pi.single j 1, isRoot_neg_single τ j⟩) = 0 := by
    rw [hUd]; exact U_Lk_Lj hjk hq b
  have e3 : (U : Module.End K (RootModule τ K))
      (Finsupp.single (Sum.inr ⟨-(Pi.single j 1 + Pi.single k 1), IsRoot.neg hadj'⟩) 1)
      (Sum.inr ⟨-Pi.single j 1, isRoot_neg_single τ j⟩) =
      b * ((stringDown τ k (-(Pi.single j 1 + Pi.single k 1)) + 1 : ℕ) : K) := by
    rw [hUd]; exact U_gamma_Lj hjk hq b hadj'
  unfold Fjk
  rw [dif_pos hadj, dif_pos hadj]
  unfold idxH idxNegPair
  rw [eRow, natMat_apply_posEquiv, natMat_apply_posEquiv, Units.val_mul, Units.val_mul,
    Module.End.mul_apply, Module.End.mul_apply, coe_xUnit, coe_xUnit,
    xOp_gamma hjk (IsRoot.neg hadj') h (-s), xOp_apply_h, map_add, map_smul, Finsupp.add_apply,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, e1, e2, e3]
  ring

/-- Entry of `U x_k(-b)` at `(h_j, e_{-(α_j+α_k)})`. -/
theorem entry_mul_xk_neg (hU : UnitStr τ K) {j k : Fin τ.rank} (hjk : j ≠ k)
    (hadj : AdjRoot τ j k) :
    ∃ N : K, N ≠ 0 ∧ ∀ (U : ModGL τ K) (b bj : K), Coord τ K k U b → Coord τ K j U bj →
      natMat τ K ((U * xUnit τ K k (-b) : ModGL τ K) : Module.End K (RootModule τ K))
        (idxH j) (idxNegPair j k hadj) = Fjk τ K j k U - b * N * bj := by
  have hadj' : IsRoot τ (Pi.single j 1 + Pi.single k 1) := hadj
  refine ⟨_, N_ne_zero hU hjk hadj', fun U b bj _ hj => ?_⟩
  have h : (-(Pi.single j 1 + Pi.single k 1) + Pi.single k 1 : Fin τ.rank → ℤ) = -Pi.single j 1 := by
    abel
  have hE := hj.E
  unfold Ecoord eRow eCol at hE
  rw [natMat_apply_posEquiv] at hE
  unfold Fjk
  rw [dif_pos hadj]
  unfold idxH idxNegPair
  rw [eRow, natMat_apply_posEquiv, natMat_apply_posEquiv, Units.val_mul, Module.End.mul_apply,
    coe_xUnit, xOp_gamma hjk.symm (IsRoot.neg hadj') h (-b), map_add, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply]
  rw [hE, smul_eq_mul]
  ring

end CFSG.LeanEval.Ore.Chev
