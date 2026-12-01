module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.G0
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.Stable
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.NarrowComb
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.NarrowStruct

/-! # The narrow part `H₂/H₃` (NS12 Lemmas L1, L3, L4) -/

@[expose] public section

namespace NikolovSegal.RelComm.AcceptSeries

universe u

open KeyThm

/-- The soluble residual is perfect. -/
theorem solRes_perfect_narrow (G : Type u) [Group G] [Finite G] :
    ⁅solRes G, solRes G⁆ = solRes G := by
  unfold solRes
  set n := Nat.card G with hn
  have hstab : ∃ k ≤ n, derivedSeries G (k + 1) = derivedSeries G k := by
    by_contra hcon
    push Not at hcon
    have key : ∀ k ≤ n + 1, Nat.card (derivedSeries G k) + k ≤ n := by
      intro k
      induction k with
      | zero => intro _; exact Subgroup.card_subgroup_dvd_card _ |> Nat.le_of_dvd Nat.card_pos
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hlt : derivedSeries G (k + 1) < derivedSeries G k := by
          refine lt_of_le_of_ne ?_ (hcon k (by omega))
          rw [derivedSeries_succ]; exact Subgroup.commutator_le_self _
        have := Subgroup.card_lt_of_lt hlt
        omega
    have := key (n + 1) le_rfl
    omega
  obtain ⟨k, hk, hkk⟩ := hstab
  have hall : ∀ m, derivedSeries G (k + m) = derivedSeries G k := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← add_assoc, derivedSeries_succ, ih, ← derivedSeries_succ, hkk]
  have h1 := hall (n - k)
  have h2 := hall (n - k + 1)
  rw [show k + (n - k) = n by omega] at h1
  rw [show k + (n - k + 1) = n + 1 by omega] at h2
  rw [← derivedSeries_succ, h2, h1]

theorem comm_comm_perfect {G : Type u} [Group G] (A P : Subgroup G) [A.Normal] [P.Normal]
    (hP : ⁅P, P⁆ = P) : ⁅⁅A, P⁆, P⁆ = ⁅A, P⁆ := by
  refine le_antisymm (Subgroup.commutator_le_left _ _) ?_
  haveI : ⁅⁅A, P⁆, P⁆.Normal := Subgroup.commutator_normal _ _
  have := three_sub ⁅⁅A, P⁆, P⁆ P P A (by rw [Subgroup.commutator_comm P A]) le_rfl
  rw [hP, Subgroup.commutator_comm] at this
  exact this

theorem H2_perfect_aux (G : Type u) [Group G] [Finite G] (H : Subgroup G) [H.Normal] :
    ⁅H2 H, solRes G⁆ = H2 H :=
  comm_comm_perfect (H1 H) (solRes G) (solRes_perfect_narrow G)

theorem H2_le_solRes {G : Type u} [Group G] (H : Subgroup G) [H.Normal] : H2 H ≤ solRes G :=
  Subgroup.commutator_le_right _ _

theorem H2_le_H {G : Type u} [Group G] (H : Subgroup G) [H.Normal] : H2 H ≤ H :=
  (H2_le_H1 H).trans (cIter_le _ H)

theorem narrow_part (hO : NikolovSegal.OutDerivedBound.{u})
    (hδ : KeyThm.QuasisimpleCommWidth.{u}) (r : ℕ) :
    ∃ c : ℕ, ∀ (G : Type u) [Group G] [Finite G] (g : Fin r → G),
      Subgroup.closure (Set.range g) = ⊤ → ∀ (H : Subgroup G) [H.Normal], H ≤ finG0 G →
      ∀ x ∈ H2 H, ∃ (a b : Fin c → Fin r → H) (y : G), y ∈ H3 H ∧
          x = (prodFin fun k => prodFin fun i =>
            ((a k i : G))⁻¹ * (g i)⁻¹ * (a k i : G) * g i *
              (((b k i : G))⁻¹ * g i * (b k i : G) * (g i)⁻¹)) * y := by
  obtain ⟨c₀, hc₀⟩ := hδ
  refine ⟨c₀ * 4 + c₀ * 4, fun G _ _ g hg H _ hH x hx => ?_⟩
  have hns : ∀ M : Subgroup G, IsBadBelow (H2 H) M →
      ∃ M' : Subgroup G, M < M' ∧ M' < H2 H ∧ ∀ a ∈ H2 H, ∀ m ∈ M', a * m * a⁻¹ ∈ M' := by
    intro M hM
    obtain ⟨hMn, hMlt, hmin, hnab, -⟩ := hM
    exact not_simple_of_le_finG0 inferInstance hMn hMlt
      ((H2_le_H H).trans hH) hmin hnab
  have hKD : H3 H ≤ Dsub H := Subgroup.commutator_le_left _ _
  obtain ⟨J, _, _, T, hTn, hTle, hTc, hTx, hTs⟩ := narrow_structure g hg (H2 H) (H3 H) (solRes G)
    (H3_le_H2 H) (H2_perfect_aux G H) (Dsub H) rfl hKD le_rfl hns
  haveI : ∀ j, (T j).Normal := hTn
  set y : Fin r → G ⧸ H3 H := fun i => ((g i : G) : G ⧸ H3 H) with hy
  have hall : TwR (⨆ j, T j) y (c₀ * 4 + c₀ * 4) := twR_iSup T y _ hTc (fun j => by
    obtain ⟨i, hi⟩ := hTs j
    exact twR_swapPair hc₀ hi y i rfl)
  obtain ⟨h, hh, he⟩ := hall _ (hTx x hx)
  have hmem : ∀ k i, ∃ a ∈ H2 H, QuotientGroup.mk' (H3 H) a = h k i := fun k i =>
    Subgroup.mem_map.mp (iSup_le hTle (hh k i))
  choose a ha hae using hmem
  let A : Fin (c₀ * 4 + c₀ * 4) → Fin r → H := fun k i => ⟨a k i, H2_le_H H (ha k i)⟩
  set L : G := prodFin fun k => prodFin fun i =>
    (a k i)⁻¹ * (g i)⁻¹ * a k i * g i with hL
  have hmk : (QuotientGroup.mk' (H3 H)) L = rnd y h := by
    have hm : ∀ {m : ℕ} (f : Fin m → G),
        (QuotientGroup.mk' (H3 H)) (prodFin f) = prodFin fun l => (QuotientGroup.mk' (H3 H)) (f l) := by
      intro m f
      simp [prodFin, map_list_prod, List.map_ofFn, Function.comp_def]
    rw [hL, hm]
    unfold rnd
    congr 1; funext k
    rw [hm]
    congr 1; funext i
    have hae' : ((a k i : G) : G ⧸ H3 H) = h k i := hae k i
    simp [hae', y]
  have hxL : QuotientGroup.mk' (H3 H) x = QuotientGroup.mk' (H3 H) L := by
    rw [hmk, ← he]; rfl
  refine ⟨A, fun _ _ => 1, L⁻¹ * x, ?_, ?_⟩
  · exact (QuotientGroup.eq).mp hxL.symm
  · simp only [OneMemClass.coe_one, inv_one, one_mul, mul_one, inv_mul_cancel_right] at *
    simp [A, hL]

end NikolovSegal.RelComm.AcceptSeries
