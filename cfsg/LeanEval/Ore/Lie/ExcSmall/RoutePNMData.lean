module

public import LeanEval.Ore.Lie.ExcSmall.RoutePInst

/-!
# Route P, non-maximal Levi: per-type data (E7 at q = 5, E6 at q = 7)

Two nodes are removed (0-indexed Bourbaki): E7 `{α2, α7}` (Levi A5), E6 `{α5, α6}` (Levi A4).
The grading `nmDeg β = ∑ nmW k * β k` weights the removed nodes by 1; the torus element
`z = ∏ torusElt i (μ ^ nmVec i)` has `∑ i, nmVec i * C i k = nmW k`, so it acts on `rootVec β` by
`μ ^ nmDeg β`.  Radical roots have `1 ≤ nmDeg β ≤ nmM τ < q - 1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

/-- Removed nodes. -/
@[expose] def nmRem : (τ : Tag) → Fin τ.rank → Bool
  | .E6 => fun i => i.val == 4 || i.val == 5
  | .E7 => fun i => i.val == 1 || i.val == 6
  | _ => fun _ => false

@[expose] def nmJ (τ : Tag) : Set (Fin τ.rank) := {i | nmRem τ i = false}

/-- Weights of the grading (1 on removed nodes). -/
@[expose] def nmW : (τ : Tag) → Fin τ.rank → ℤ
  | .E6 => ![0, 0, 0, 0, 1, 1]
  | .E7 => ![0, 1, 0, 0, 0, 0, 1]
  | _ => fun _ => 0

@[expose] def nmDeg (τ : Tag) (β : Fin τ.rank → ℤ) : ℤ := ∑ k, nmW τ k * β k

/-- `nmDeg` as an additive map (the grading `ρ` of `radical_fpf_nm`). -/
@[expose] def nmDegHom (τ : Tag) : (Fin τ.rank → ℤ) →+ ℤ where
  toFun := nmDeg τ
  map_zero' := by simp [nmDeg]
  map_add' a b := by simp [nmDeg, mul_add, Finset.sum_add_distrib]

/-- Exponent vector with `∑ i, nmVec i * C i k = nmW k`. -/
@[expose] def nmVec : (τ : Tag) → Fin τ.rank → ℤ
  | .E6 => ![2, 3, 4, 6, 5, 3]
  | .E7 => ![3, 5, 6, 9, 7, 5, 3]
  | _ => fun _ => 0

/-- Max degree of a radical root. -/
@[expose] def nmM : Tag → ℕ
  | .E6 => 3 | .E7 => 3 | _ => 0

/-- Field sizes handled: E7 over `𝔽_5`-sized fields... exactly the two uncovered residues. -/
@[expose] def nmGood : Tag → ℕ → Prop
  | .E6, n => n = 7
  | .E7, n => n = 5
  | _, _ => False

-- ## Piece 2: the level torus

theorem nmVec_key (τ : Tag) (h : τ = .E6 ∨ τ = .E7) : ∀ k : Fin τ.rank,
    ∑ i, nmVec τ i * τ.cartan i k = nmW τ k := by
  rcases h with rfl | rfl <;> decide

theorem nmW_eq_zero (τ : Tag) : ∀ i : Fin τ.rank, nmRem τ i = false → nmW τ i = 0 := by
  cases τ <;> decide

theorem nmW_eq_one (τ : Tag) : ∀ i : Fin τ.rank, nmRem τ i ≠ false → nmW τ i = 1 := by
  cases τ <;> decide

theorem nmW_nonneg (τ : Tag) : ∀ i : Fin τ.rank, 0 ≤ nmW τ i := by
  cases τ <;> decide

theorem nmDeg_single (τ : Tag) (i : Fin τ.rank) (hi : i ∈ nmJ τ) :
    nmDeg τ (Pi.single i 1) = 0 := by
  classical
  unfold nmDeg
  rw [Finset.sum_eq_single i]
  · simp [nmW_eq_zero τ i hi]
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem nmDeg_le (τ : Tag) (h : τ = .E6 ∨ τ = .E7) :
    ∀ α ∈ rootFinset τ, nmDeg τ α ≤ (nmM τ : ℤ) := by
  intro α hα
  rw [rootFinset, List.mem_toFinset, List.mem_map] at hα
  obtain ⟨k, hk, rfl⟩ := hα
  rw [List.mem_range] at hk
  revert k
  rcases h with rfl | rfl <;> decide +kernel

theorem nmDeg_spec (τ : Tag) (h : τ = .E6 ∨ τ = .E7) :
    ∀ α ∈ parabolicRadicalRoots τ (nmJ τ), 1 ≤ nmDeg τ α ∧ nmDeg τ α ≤ nmM τ := by
  intro α hα
  obtain ⟨hroot, hpos, i, hi, hαi⟩ := mem_parabolicRadicalRoots_iff.1 hα
  have hnn := (IsRoot.height_pos_iff hroot).1 hpos
  refine ⟨?_, nmDeg_le τ h α (mem_rootFinset.2 hroot)⟩
  have hi' : nmRem τ i ≠ false := fun hh => hi hh
  have h1 : 1 ≤ α i := by have := hnn i; omega
  unfold nmDeg
  calc (1 : ℤ) ≤ nmW τ i * α i := by rw [nmW_eq_one τ i hi']; omega
    _ ≤ ∑ k, nmW τ k * α k :=
      Finset.single_le_sum (f := fun k => nmW τ k * α k)
        (fun k _ => mul_nonneg (nmW_nonneg τ k) (hnn k)) (Finset.mem_univ i)

theorem nm_levelTorus (τ : Tag) {K : Type} [Field K] [Finite K]
    (hK : nmGood τ (Nat.card K)) :
    ∃ lam : Kˣ, (∀ k : ℕ, 0 < k → k ≤ nmM τ → lam ^ k ≠ 1) ∧ ∃ z ∈ torusGroup τ K,
      (∀ j, (z : Module.End K (RootModule τ K)) (hVec τ K j) = hVec τ K j) ∧
      ∀ {β : Fin τ.rank → ℤ}, IsRoot τ β →
        (z : Module.End K (RootModule τ K)) (rootVec τ K β) =
          ((lam ^ nmDeg τ β : Kˣ) : K) • rootVec τ K β := by
  classical
  have h : τ = .E6 ∨ τ = .E7 := by
    cases τ <;> simp only [nmGood] at hK <;> first | exact absurd hK id | simp
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨μ, hμ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf μ = Nat.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hμ, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨z, hz, hzh, hza⟩ := torus_exp_act (τ := τ) (K := K) (nmVec τ) μ
  refine ⟨μ, fun k hk hkm hk1 => ?_, z, hz, hzh, fun {β} hβ => ?_⟩
  · rw [← orderOf_dvd_iff_pow_eq_one, hord] at hk1
    have h1 := Nat.le_of_dvd hk hk1
    rcases h with rfl | rfl <;> simp only [nmGood] at hK <;> simp only [nmM] at hkm <;> omega
  · rw [hza hβ]
    congr 3
    unfold nmDeg
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← nmVec_key τ h j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end CFSG.LeanEval.Ore.ExcSmall
