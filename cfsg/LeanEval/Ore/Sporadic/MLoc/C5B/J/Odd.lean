module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.Table
public import Mathlib.GroupTheory.Sylow

/-!
# C5B-J: `Γ` has no non-trivial odd normal subgroup (from Sylow tables and witnesses)
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData Pointwise

/-- a normal subgroup whose order is divisible by `p` meets every Sylow `p`-subgroup non-trivially -/
theorem exists_mem_inf_sylow {Γ : Type*} [Group Γ] [Finite Γ] (K : Subgroup Γ) [K.Normal]
    {p : ℕ} [Fact p.Prime] (T : Sylow p Γ) (hdvd : p ∣ Nat.card K) :
    ∃ y ∈ K, y ∈ (T : Subgroup Γ) ∧ y ≠ 1 := by
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) p hdvd
  have hxo : orderOf (x : Γ) = p := by rw [Subgroup.orderOf_coe]; exact hx
  have hp : IsPGroup p (Subgroup.zpowers (x : Γ)) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, hxo, pow_one]
  obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
  obtain ⟨s, hs⟩ := MulAction.exists_smul_eq Γ T Q
  have hxQ : (x : Γ) ∈ (Q : Subgroup Γ) := hQ (Subgroup.mem_zpowers _)
  rw [← hs, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hxQ
  have h1 : (MulAut.conj s)⁻¹ • (x : Γ) = s⁻¹ * x * s := by
    rw [MulAut.smul_def, ← map_inv MulAut.conj, MulAut.conj_apply]; simp
  rw [h1] at hxQ
  refine ⟨s⁻¹ * x * s, ?_, ?_, ?_⟩
  · have := (inferInstance : K.Normal).conj_mem (x : Γ) x.2 s⁻¹
    simpa using this
  · exact hxQ
  · intro h
    have : (x : Γ) = 1 := by
      have : s * (s⁻¹ * x * s) * s⁻¹ = (x : Γ) := by group
      rw [← this, h]; group
    rw [this, orderOf_one] at hxo
    exact absurd hxo.symm (Nat.Prime.one_lt (Fact.out : p.Prime)).ne'

variable {G : Type*} [Group G] {D : HeisData G} [Finite G]

namespace JSetup

variable (S : JSetup D)

/-- commutator matrix of `γ` (matrix `Y`, inverse matrix `Yinv`) with the word `h` -/
@[expose] def witMc (Y Yinv : List (List ℕ)) (h : List ℕ) : List (List ℕ) :=
  mmul (wordMat S.MA S.MAi S.MB S.MBi (invWord h))
    (mmul Yinv (mmul (wordMat S.MA S.MAi S.MB S.MBi h) Y))

/-- the witness check: `[γ, h]` has even order `e` (certified on matrices) -/
@[expose] def WitOK (Y Yinv : List (List ℕ)) (h : List ℕ) (e : ℕ) : Prop :=
  mmul Yinv Y = idM ∧ e % 2 = 0 ∧ mpow (S.witMc Y Yinv h) e = idM ∧
    mpow (S.witMc Y Yinv h) (e / 2) ≠ idM

variable {S}

theorem witness_contra (hCs : Nat.card S.Cs ≤ 6048000) (K : Subgroup S.Gam) [K.Normal]
    (hodd : Odd (Nat.card K)) {γ : S.Gam} (hγ : γ ∈ K) {Y Yinv : List (List ℕ)} {h : List ℕ}
    {e : ℕ} (hr : S.Reach γ Y) (hW : S.WitOK Y Yinv h e) : False := by
  obtain ⟨hYi, he, hc1, hc2⟩ := hW
  have rYi := JSetup.Reach_inv hr hYi
  have rh := S.Reach_word h
  have rhi : S.Reach (S.wordGam h)⁻¹ (wordMat S.MA S.MAi S.MB S.MBi (invWord h)) := by
    rw [← S.wordGam_inv]; exact S.Reach_word _
  have rc : S.Reach (γ * S.wordGam h * γ⁻¹ * (S.wordGam h)⁻¹) (S.witMc Y Yinv h) :=
    JSetup.Reach_mul (JSetup.Reach_mul (JSetup.Reach_mul hr rh) rYi) rhi
  set c := γ * S.wordGam h * γ⁻¹ * (S.wordGam h)⁻¹ with hcdef
  have hcK : c ∈ K := by
    have h1 : (S.wordGam h) * γ⁻¹ * (S.wordGam h)⁻¹ ∈ K :=
      (inferInstance : K.Normal).conj_mem _ (K.inv_mem hγ) _
    have : c = γ * ((S.wordGam h) * γ⁻¹ * (S.wordGam h)⁻¹) := by rw [hcdef]; group
    rw [this]; exact K.mul_mem hγ h1
  have hce : c ^ e = 1 := by
    have := JSetup.Reach_pow rc e
    rw [hc1] at this
    exact JSetup.Reach_unique_el hCs this JSetup.Reach_one
  have hc'K : c ^ (e / 2) ∈ K := K.pow_mem hcK _
  have hsq : (c ^ (e / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show e / 2 * 2 = e by omega, hce]
  have hord : orderOf (c ^ (e / 2)) = 1 := by
    have h1 : orderOf (c ^ (e / 2)) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    have h2 : orderOf (c ^ (e / 2)) ∣ Nat.card K := by
      have := orderOf_dvd_natCard (⟨c ^ (e / 2), hc'K⟩ : K)
      rwa [Subgroup.orderOf_mk] at this
    rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h | h
    · exact h
    · rw [h] at h2
      exact absurd (Odd.of_dvd_nat hodd h2) (by decide)
  have h1 : c ^ (e / 2) = 1 := orderOf_eq_one_iff.1 hord
  have := JSetup.Reach_pow rc (e / 2)
  rw [h1] at this
  exact hc2 (JSetup.Reach_unique_mat hCs this JSetup.Reach_one (WFM_mpow _ _) WFM_idM)

/-- witness default -/
@[expose] def witD : List ℕ × ℕ × ℕ := ([], 0, 0)

theorem not_dvd_odd_normal (hCs : Nat.card S.Cs ≤ 6048000) {p v : ℕ} [Fact p.Prime]
    (hGam : Nat.card S.Gam = 1209600) (gensW : List (List ℕ))
    (rows : List (List (List ℕ) × ℕ × ℕ)) (wits : List (List ℕ × ℕ × ℕ))
    (hn : rows.length = p ^ v) (hidx : ¬ p ∣ 1209600 / p ^ v) (hdiv : p ^ v ∣ 1209600)
    (h0 : mat rows 0 = idM)
    (hpar : ∀ i < rows.length, 0 < i → (rows.getD i rowD).2.1 < i ∧
      (rows.getD i rowD).2.2 < 2 * gensW.length ∧
      mat rows i = mmul (S.genMat gensW (rows.getD i rowD).2.2) (mat rows (rows.getD i rowD).2.1))
    (hclos : ∀ i < rows.length, ∀ k < 2 * gensW.length, ∃ i' < rows.length,
      mat rows i' = mmul (S.genMat gensW k) (mat rows i))
    (hwf : ∀ i < rows.length, WFM (mat rows i))
    (hnodup : (rows.map (·.1)).Nodup)
    (hwit : ∀ i < rows.length, 0 < i → (wits.getD i witD).2.1 < rows.length ∧
      S.WitOK (mat rows i) (mat rows (wits.getD i witD).2.1) (wits.getD i witD).1
        (wits.getD i witD).2.2)
    (K : Subgroup S.Gam) [K.Normal] (hodd : Odd (Nat.card K)) : ¬ p ∣ Nat.card K := by
  have hne : 0 < rows.length := by rw [hn]; exact pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨T, hTcard, hup, -⟩ := exists_table_subgroup hCs gensW rows h0 hpar hclos hwf hnodup hne
  have hP : IsPGroup p T := IsPGroup.of_card (n := v) (hTcard.trans hn)
  have hidx' : ¬ p ∣ T.index := by
    have h1 := Subgroup.card_mul_index T
    rw [hTcard, hn, hGam] at h1
    have : T.index = 1209600 / p ^ v := by
      rw [← h1, Nat.mul_div_cancel_left _ (pow_pos (Fact.out : p.Prime).pos _)]
    rw [this]; exact hidx
  intro hdvd
  obtain ⟨y, hyK, hyT, hy1⟩ := exists_mem_inf_sylow K (hP.toSylow hidx') hdvd
  rw [IsPGroup.toSylow_coe] at hyT
  obtain ⟨i, hi, hr⟩ := hup y hyT
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [h0] at hr
    exact hy1 (JSetup.Reach_unique_el hCs hr JSetup.Reach_one)
  · obtain ⟨hj, hW⟩ := hwit i hi hpos
    exact witness_contra hCs K hodd hyK hr hW

end JSetup

end CFSG.LeanEval.Ore.M.C5B
