module

public import LeanEval.FiveTransitive.Hyp
public import LeanEval.FiveTransitive.AltNumeric
public import CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds
public import CFSG.Permutation.FiveTransitive.Reduction
public import LeanEval.FiveTransitive.LieSuzuki
public import LeanEval.FiveTransitive.LieRee
public import LeanEval.FiveTransitive.ReeF4Glue

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction

theorem pow4_le_descFactorial (x : ℕ) : x ^ 4 ≤ (x + 3).descFactorial 4 := by
  rw [descFactorial_four_eq]
  have h1 : x ≤ x + 1 := by omega
  have h2 : x ≤ x + 2 := by omega
  have h3 : x ≤ x + 3 := by omega
  calc x ^ 4 = x * x * x * x := by ring
    _ ≤ (x + 3) * (x + 2) * (x + 1) * x :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h2) h1) le_rfl

/-- `(n)_4 ∣ |N|` and a proper subgroup of index `n`. -/
theorem SocleSetup.exists_index {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N) :
    (Fintype.card X).descFactorial 4 ∣ Nat.card N ∧
      ∃ H : Subgroup N, H ≠ ⊤ ∧ H.index = Fintype.card X := by
  classical
  have h81 := h.card_ge
  obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  haveI h4' : IsMultiplyPretransitive N X 4 := h.four
  haveI h2' : IsMultiplyPretransitive N X 2 :=
    isMultiplyPretransitive_of_le (n := 4) (by norm_num) (by rw [Nat.card_eq_fintype_card]; omega)
  haveI : IsPretransitive N X := isPretransitive_of_is_two_pretransitive
  refine ⟨CFSG.FiveTransitive.descFactorial_dvd_card_of_isMultiplyPretransitive N X 4 (by omega) h4',
    stabilizer N x, ?_, ?_⟩
  · intro htop
    have : (stabilizer N x).index = Fintype.card X := by
      rw [index_stabilizer_of_transitive N x, Nat.card_eq_fintype_card]
    rw [htop, Subgroup.index_top] at this
    omega
  · rw [index_stabilizer_of_transitive N x, Nat.card_eq_fintype_card]

/-- Numeric contradiction: `(n)_4 ≤ C` with `n > M + 2` and `C < M⁴`. -/
theorem numeric_contra {n M C : ℕ} (hn : M + 3 ≤ n) (hdvd : n.descFactorial 4 ≤ C)
    (hC : C < M ^ 4) : False := by
  obtain ⟨x, rfl⟩ : ∃ x, n = x + 3 := ⟨n - 3, by omega⟩
  have := pow4_le_descFactorial x
  have h2 : M ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left (by omega) 4
  omega

/-! ### Tits group: order only -/

theorem not_lie_tits_aux {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (hv : TauCeti.LieTypeIndex.tits.Valid)
    (e : N ≃* (TauCeti.CFSGIndex.lie ⟨.tits, hv⟩).Group) : False := by
  have hord : Nat.card N = CFSG.Open.orderTits := by
    have := CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds ⟨.tits, hv⟩ N ⟨e⟩
    simpa [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula] using this
  obtain ⟨hdvd, -⟩ := h.exists_index
  have hN : 0 < Nat.card N := Nat.card_pos
  have hle := Nat.le_of_dvd hN hdvd
  rw [hord] at hle
  have h81 := h.card_ge
  have hT : CFSG.Open.orderTits = 17971200 := by unfold CFSG.Open.orderTits; norm_num
  rw [hT] at hle
  exact numeric_contra (M := 66) (n := Fintype.card X) (C := 17971200) (by omega) hle (by norm_num)


/-! ### Numerics -/

theorem sz_card_le (Q : ℕ) (hQ : 1 ≤ Q) : Q ^ 2 * (Q ^ 2 + 1) * (Q - 1) ≤ 2 * Q ^ 5 := by
  have h1 : Q ^ 2 + 1 ≤ 2 * Q ^ 2 := by nlinarith
  have h2 : Q - 1 ≤ Q := Nat.sub_le _ _
  calc Q ^ 2 * (Q ^ 2 + 1) * (Q - 1) ≤ Q ^ 2 * (2 * Q ^ 2) * Q := by gcongr
    _ = 2 * Q ^ 5 := by ring

theorem f4_card_le (Q : ℕ) (hQ : 1 ≤ Q) :
    Q ^ 12 * (Q ^ 6 + 1) * (Q ^ 4 - 1) * (Q ^ 3 + 1) * (Q - 1) ≤ 4 * Q ^ 26 := by
  have h1 : Q ^ 6 + 1 ≤ 2 * Q ^ 6 := by nlinarith [Nat.one_le_pow 6 Q hQ]
  have h2 : Q ^ 4 - 1 ≤ Q ^ 4 := Nat.sub_le _ _
  have h3 : Q ^ 3 + 1 ≤ 2 * Q ^ 3 := by nlinarith [Nat.one_le_pow 3 Q hQ]
  have h4 : Q - 1 ≤ Q := Nat.sub_le _ _
  calc Q ^ 12 * (Q ^ 6 + 1) * (Q ^ 4 - 1) * (Q ^ 3 + 1) * (Q - 1)
      ≤ Q ^ 12 * (2 * Q ^ 6) * Q ^ 4 * (2 * Q ^ 3) * Q := by gcongr
    _ = 4 * Q ^ 26 := by ring

/-! ### Minimal-degree lower bounds (OPEN: the group-theoretic input)

These are deliberately weak: only `n⁴ ≥ K` is needed, i.e. `n ≳ q^{5/4}` (Sz), `q^{7/4}` (Ree),
`q^{13/2}` (²F₄); the true minimal degrees are `q²+1`, `q³+1`, `≈ q^{10}`. -/

/-! ### Assembly -/

theorem SocleSetup.false_of_index {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    {G : Type} [Group G] (e : N ≃* G) {K C : ℕ}
    (hbound : ∀ H : Subgroup G, H ≠ ⊤ → K ≤ H.index ^ 4)
    (hcard : Nat.card N ≤ C) (hKC : 256 * C < 81 * K) : False := by
  obtain ⟨hdvd, H, hH, hidx⟩ := h.exists_index
  have hle : (Fintype.card X).descFactorial 4 ≤ C :=
    (Nat.le_of_dvd Nat.card_pos hdvd).trans hcard
  have hne : H.map e.toMonoidHom ≠ ⊤ := by
    intro htop
    apply hH
    have := congrArg (Subgroup.comap e.toMonoidHom) htop
    rwa [Subgroup.comap_map_eq_self_of_injective e.injective, Subgroup.comap_top] at this
  have hlt := hbound _ hne
  have h3 : (H.map e.toMonoidHom).index = H.index := Subgroup.index_map_equiv H e
  rw [h3, hidx] at hlt
  have h81 := h.card_ge
  obtain ⟨x, hx⟩ : ∃ x, Fintype.card X = x + 3 := ⟨Fintype.card X - 3, by omega⟩
  rw [hx] at hlt hle
  have hx78 : 78 ≤ x := by omega
  have h4 := pow4_le_descFactorial x
  have h5 : 3 * (x + 3) ≤ 4 * x := by omega
  have h6 : (3 * (x + 3)) ^ 4 ≤ (4 * x) ^ 4 := Nat.pow_le_pow_left h5 4
  have h7 : 81 * (x + 3) ^ 4 ≤ 256 * x ^ 4 := by
    calc 81 * (x + 3) ^ 4 = (3 * (x + 3)) ^ 4 := by ring
      _ ≤ (4 * x) ^ 4 := h6
      _ = 256 * x ^ 4 := by ring
  have h8 : 81 * K ≤ 81 * (x + 3) ^ 4 := Nat.mul_le_mul_left _ hlt
  have h9 : 256 * x ^ 4 ≤ 256 * C := Nat.mul_le_mul_left _ (h4.trans hle)
  omega

/-- **Node LIE-SzRee.** The socle cannot be Suzuki, Ree, `²F₄(q)` or the Tits group.
 -/
theorem SocleSetup.not_lie_SzRee (hCFSG : TauCeti.ClassificationStatement.{0})
    {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (ih : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (Q : Subgroup (Perm Y)),
      5 ≤ Fintype.card Y → Fintype.card Y < Fintype.card X → IsMultiplyPretransitive Q Y 5 →
      alternatingGroup Y ≤ Q ∨ (Fintype.card Y = 12 ∧ Nat.card Q = 95040) ∨
        (Fintype.card Y = 24 ∧ Nat.card Q = 244823040))
    (d : TauCeti.ValidLieTypeIndex)
    (hd : (∃ m, d.1 = .suzuki m) ∨ (∃ m, d.1 = .reeG2 m) ∨ (∃ m, d.1 = .reeF4 m) ∨ d.1 = .tits)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  have hord := fun (idx : TauCeti.ValidLieTypeIndex) (G : Type) [Group G] [Finite G]
      (e : Nonempty (G ≃* (TauCeti.CFSGIndex.lie idx).Group)) =>
    CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds idx G e
  have h81 := h.card_ge
  rcases hd with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | rfl
  · have hc : Nat.card N = CFSG.Open.orderSuzuki (2 ^ (2 * m + 1)) := by
      simpa [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula] using hord ⟨_, hv⟩ N ⟨e⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨hdvd, -⟩ := h.exists_index
      have := Nat.le_of_dvd Nat.card_pos hdvd
      rw [hc] at this
      have h20 : CFSG.Open.orderSuzuki (2 ^ (2 * 0 + 1)) = 20 := by
        simp [CFSG.Open.orderSuzuki]
      rw [h20] at this
      exact numeric_contra (M := 66) (n := Fintype.card X) (C := 20) (by omega) this (by norm_num)
    · exact h.not_lie_suzuki m hm hv e
  · have hc : Nat.card N = CFSG.Open.orderRee (3 ^ (2 * m + 1)) := by
      simpa [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula] using hord ⟨_, hv⟩ N ⟨e⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨hdvd, -⟩ := h.exists_index
      have := Nat.le_of_dvd Nat.card_pos hdvd
      rw [hc] at this
      have h20 : CFSG.Open.orderRee (3 ^ (2 * 0 + 1)) = 1512 := by
        simp [CFSG.Open.orderRee]
      rw [h20] at this
      exact numeric_contra (M := 66) (n := Fintype.card X) (C := 1512) (by omega) this (by norm_num)
    · exact h.not_lie_ree m hm hv e
  · have hc : Nat.card N = CFSG.Open.orderTwistedF4 (2 ^ (2 * m + 1)) := by
      simpa [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula] using hord ⟨_, hv⟩ N ⟨e⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨hdvd, -⟩ := h.exists_index
      have := Nat.le_of_dvd Nat.card_pos hdvd
      rw [hc] at this
      have h20 : CFSG.Open.orderTwistedF4 (2 ^ (2 * 0 + 1)) = 35942400 := by
        simp [CFSG.Open.orderTwistedF4]
      rw [h20] at this
      exact numeric_contra (M := 78) (n := Fintype.card X) (C := 35942400) (by omega) this
        (by norm_num)
    · exact h.not_lie_reeF4 m hm hv e
  · exact not_lie_tits_aux h hv e

end CFSG.Applications.LeanEval.FiveTransitive
