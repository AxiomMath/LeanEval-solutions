module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.T2
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.T5Data

/-!
# C5B-J: the Sylow 5-subgroup `T₅` of `Γ = C(w)/⟨z⟩`

For a `JSetup` whose matrices are the literals `MA0, MAi0, MB0, MBi0`, the table `T5.rows` (25 matrices)
is the matrix table of a subgroup `T ≤ Γ` of order `25 = |Γ|₅`; so every 5-element of `C(w)` is conjugate
in `C(w)` to an element acting on `Q/Z` by one of the 25 matrices.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData
open scoped Pointwise

variable {G : Type*} [Group G] {D : HeisData G} [Finite G]

namespace T5

open JSetup
open T2 (wm)

@[expose] def Lat5 (i : ℕ) : List (List ℕ) := mat rows i

@[expose] def rowOK (i : ℕ) : Bool :=
  if i = 0 then Lat5 0 == idM
  else
    let p := rows.getD i rowD
    decide (p.2.1 < i) && decide (p.2.2 < 2 * Gw.length) &&
      Lat5 i == mmul (GM.getD p.2.2 []) (Lat5 p.2.1)

@[expose] def clRow (i : ℕ) : Bool :=
  (List.range (2 * Gw.length)).all fun k =>
    decide ((Tab.getD k []).getD i 0 < 25) &&
      Lat5 ((Tab.getD k []).getD i 0) == mmul (GM.getD k []) (Lat5 i)

@[expose] def wfRow (i : ℕ) : Bool := decide (WFM (Lat5 i))

theorem rows_length : rows.length = 25 := by decide +kernel
theorem GM_eq : GM = (List.range (2 * Gw.length)).map fun k => wm (genWord Gw k) := by decide +kernel
theorem rows_nodup : (rows.map (·.1)).Nodup := by decide +kernel
theorem rowOK_all : (List.range 25).all rowOK = true := by decide +kernel
theorem clRow_all : (List.range 25).all clRow = true := by decide +kernel
theorem wfRow_all : (List.range 25).all wfRow = true := by decide +kernel

end T5


theorem T5.genMat_eq {S : JSetup D} (hT : T2Hyp S) {k : ℕ} (hk : k < 2 * T5.Gw.length) :
    S.genMat T5.Gw k = T5.GM.getD k [] := by
  have : S.genMat T5.Gw k = T2.wm (JSetup.genWord T5.Gw k) := by
    unfold JSetup.genMat T2.wm
    rw [hT.hMA, hT.hMAi, hT.hMB, hT.hMBi]
  rw [this, T5.GM_eq]
  simp [List.getD_eq_getElem?_getD, hk]

variable {S : JSetup D}

namespace JSetup

theorem T5.rowOK_of {i : ℕ} (hi : i < 25) : T5.rowOK i = true := by
  have := T5.rowOK_all
  rw [List.all_eq_true] at this
  exact this i (List.mem_range.2 hi)

theorem exists_T5 (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) :
    ∃ T : Subgroup S.Gam, Nat.card T = 25 ∧
      (∀ γ ∈ T, ∃ i < 25, S.Reach γ (T5.Lat5 i)) ∧ (∀ i < 25, ∃ γ ∈ T, S.Reach γ (T5.Lat5 i)) := by
  have hlen := T5.rows_length
  have h := S.exists_table_subgroup hCs T5.Gw T5.rows
    (by have := T5.rowOK_of (show 0 < 25 by norm_num); simpa [T5.rowOK, T5.Lat5] using this)
    (by
      intro i hi hpos
      have := T5.rowOK_of (show i < 25 by omega)
      simp only [T5.rowOK, T5.Lat5, if_neg (by omega : ¬ i = 0), Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at this
      obtain ⟨⟨h1, h2⟩, h3⟩ := this
      refine ⟨h1, h2, ?_⟩
      rw [T5.genMat_eq hT h2]
      exact h3)
    (by
      intro i hi k hk
      have := T5.clRow_all
      rw [List.all_eq_true] at this
      have := this i (List.mem_range.2 (by omega))
      simp only [T5.clRow, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at this
      obtain ⟨h1, h2⟩ := this k hk
      exact ⟨(T5.Tab.getD k []).getD i 0, by omega, by rw [T5.genMat_eq hT hk]; exact h2⟩)
    (by
      intro i hi
      have := T5.wfRow_all
      rw [List.all_eq_true] at this
      have := this i (List.mem_range.2 (by omega))
      simp only [T5.wfRow] at this
      exact of_decide_eq_true this)
    T5.rows_nodup (by omega)
  rw [hlen] at h
  exact h


theorem fact5 : (1209600 : ℕ).factorization 5 = 2 := by
  have : (1209600 : ℕ) = 5 ^ 2 * 48384 := by norm_num
  rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow (by norm_num), Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  simp

theorem exists_conj_Lat5 (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) {g : G} (hg : g ∈ S.Cs) {n : ℕ}
    (hord : orderOf g = 5 ^ n) : ∃ c ∈ S.Cs, ∃ i < 25, Act D (c * g * c⁻¹) (T5.Lat5 i) := by
  obtain ⟨T, hTc, hTup, -⟩ := S.exists_T5 hT hCs
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let P : Sylow 5 S.Gam := Sylow.ofCard T (by rw [hTc, card_Gam hCs, fact5]; norm_num)
  have hP : (P : Subgroup S.Gam) = T := rfl
  let g0 : S.Cs := ⟨g, hg⟩
  let γ : S.Gam := QuotientGroup.mk g0
  have hγ : orderOf γ ∣ 5 ^ n := by
    have h1 : orderOf γ ∣ orderOf g0 := orderOf_map_dvd (QuotientGroup.mk' S.zsub) g0
    have h2 : orderOf g0 = orderOf g := Subgroup.orderOf_mk g hg
    rw [← hord, ← h2]; exact h1
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).1 hγ
  have hpg : IsPGroup 5 (Subgroup.zpowers γ) := IsPGroup.of_card (n := m) (by rw [Nat.card_zpowers, hm])
  obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq S.Gam Q P
  have hmem : c * γ * c⁻¹ ∈ T := by
    have h1 := Subgroup.smul_mem_pointwise_smul γ (MulAut.conj c) (Q : Subgroup S.Gam) (hQ (Subgroup.mem_zpowers γ))
    have h2 : (MulAut.conj c) • (Q : Subgroup S.Gam) = T := by
      rw [← hP, ← hc, Sylow.smul_def]; rfl
    rw [h2] at h1
    simpa [MulAut.smul_def] using h1
  obtain ⟨i, hi, c1, hc1, hA⟩ := hTup _ hmem
  obtain ⟨c0, rfl⟩ := QuotientGroup.mk_surjective c
  refine ⟨(c0 : G), c0.2, i, hi, ?_⟩
  have hq : (QuotientGroup.mk (c0 * g0 * c0⁻¹) : S.Gam) = QuotientGroup.mk c1 := by
    rw [← hc1]; simp [γ]
  have hz := (QuotientGroup.eq).1 hq
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hz
  obtain ⟨m, hm⟩ := D.zpow_exists_nat (-k)
  have hx : (c0 : G) * g * (c0 : G)⁻¹ = (c1 : G) * D.z ^ m := by
    rw [← hm]
    have hk' : ((c0 * g0 * c0⁻¹)⁻¹ * c1 : S.Cs) = ((D.z ^ k : G) : G) := hk.symm
    have : ((c0 : G) * g * (c0 : G)⁻¹)⁻¹ * (c1 : G) = D.z ^ k := by
      simpa [g0] using hk'
    have h2 : (c1 : G) = ((c0 : G) * g * (c0 : G)⁻¹) * D.z ^ k := by
      rw [← this]; group
    rw [h2]; group
  rw [hx]
  exact Act_zpow _ _ _ hA

end JSetup

end CFSG.LeanEval.Ore.M.C5B
