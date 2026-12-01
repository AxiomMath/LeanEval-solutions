module

public import LeanEval.Ore.Sporadic.J4C.TabCheckS
public import LeanEval.Ore.Sporadic.J4C.TabCheckL

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open CFSG.LeanEval.Ore.CertKitBig Equiv

@[expose] noncomputable def gamL (a : Nat) : Gam :=
  if a = 0 then gam1 else if a = 1 then gam1⁻¹ else if a = 2 then gam2 else gam2⁻¹

@[expose] noncomputable def wordGam (w : List Nat) : Gam := (w.map gamL).prod

theorem genT_lt (a : Nat) {p : Nat} (hp : p < 1980) : genT a p < 1980 := by
  unfold genT
  split_ifs
  · exact tab_lt tab_c1 hp
  · exact tab_lt tab_c1' hp
  · exact tab_lt tab_c2 hp
  · exact tab_lt tab_c2' hp

theorem app_rho_gamL (a : Nat) {p : Nat} (hp : p < 1980) : app (rho (gamL a)) p = genT a p := by
  unfold gamL genT
  split_ifs
  · exact app_rho_gam1 hp
  · rw [map_inv]; exact app_rho_gam1_inv hp
  · exact app_rho_gam2 hp
  · rw [map_inv]; exact app_rho_gam2_inv hp

theorem app_rho_wordGam : ∀ (w : List Nat) {p : Nat}, p < 1980 →
    app (rho (wordGam w)) p = evalW w p := by
  intro w
  induction w with
  | nil => intro p hp; simp [wordGam, evalW, app_one]
  | cons a w ih =>
    intro p hp
    have e : wordGam (a :: w) = gamL a * wordGam w := by simp [wordGam]
    rw [e, map_mul, app_mul, ih hp]
    have hlt : evalW w p < 1980 := by
      clear ih e
      induction w generalizing p with
      | nil => simpa [evalW] using hp
      | cons b w ih2 => exact genT_lt b (ih2 hp)
    rw [app_rho_gamL a hlt]
    rfl

theorem evalW_lt (w : List Nat) {p : Nat} (hp : p < 1980) : evalW w p < 1980 := by
  induction w with
  | nil => simpa [evalW] using hp
  | cons b w ih => exact genT_lt b ih

theorem tab_pos {F Fi : Nat} (h : tabOK F Fi = true) {i : Nat} (hi : i < 1980) :
    ap11 Fi (ap11 F i) = i := tab_inv h hi

theorem letters_mem' {l : Nat} (hl : l < 20) :
    ∃ σ ∈ Gp, (∀ p < 1980, letT l p = app σ p) ∧ (∀ p < 1980, letV l p = app σ⁻¹ p) := by
  have h := letters_ok
  rw [lettersOK, List.all_eq_true] at h
  have h1 := h l (List.mem_range.2 hl)
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨hA, hB⟩, hC⟩ := h1
  have hw : ∀ p < 1980, letT l p = app (rho (wordGam (LWORDS.getD l []))) p := by
    intro p hp
    rw [app_rho_wordGam _ hp]
    exact hC p (List.mem_range.2 hp)
  refine ⟨rho (wordGam (LWORDS.getD l [])), MonoidHom.mem_range.2 ⟨_, rfl⟩, hw, fun p hp => ?_⟩
  set σ := rho (wordGam (LWORDS.getD l []))
  have hq : app σ⁻¹ p < 1980 := app_lt _ hp
  have h2 : letT l (app σ⁻¹ p) = p := by
    rw [hw _ hq, app_app_inv]
  have h3 := tab_inv hB (i := app σ⁻¹ p) hq
  -- hB : tabOK (LETIS l) (LETS l); letV l (letT l q) = q needs tabOK (LETS l) (LETIS l)
  have h4 := tab_inv hA (i := app σ⁻¹ p) hq
  unfold letT letV at *
  rw [h2] at h4
  exact h4

theorem cntN_vals : cntN 0 = 1980 ∧ cntN 1 = 336 ∧ cntN 2 = 4 := by
  unfold cntN; rw [cnt_ok]; decide

theorem treeFacts' : TreeFacts Gp 3 tdat where
  letters l hl := letters_mem' hl
  shape i hi k hk hk0 := by
    have h := shape_ok
    rw [shapeOK, List.all_eq_true] at h
    have h1 := h i (List.mem_range.2 hi)
    rw [List.all_eq_true] at h1
    have h2 := h1 k (List.mem_range.2 hk)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h2
    rcases h2 with h2 | h2
    · omega
    · exact h2

theorem fixC' : ∀ i < 3, ∀ k < tdat.cnt i, ∀ j < i, tdat.tev i k j = j := by
  intro i hi k hk j hj
  have h := fix_ok
  rw [fixOK, List.all_eq_true] at h
  have h1 := h i (List.mem_range.2 hi)
  rw [List.all_eq_true] at h1
  have h2 := h1 k (List.mem_range.2 hk)
  rw [List.all_eq_true] at h2
  simpa using h2 j (List.mem_range.2 hj)

theorem posC' : ∀ i < 3, ∀ k < tdat.cnt i, posN i (tdat.tev i k i) = k := by
  intro i hi k hk
  have h := pos_ok
  rw [posOK, List.all_eq_true] at h
  have h1 := h i (List.mem_range.2 hi)
  rw [List.all_eq_true] at h1
  simpa using h1 k (List.mem_range.2 hk)

theorem prodC_tdat : prodC tdat.cnt 0 3 = 2661120 := by
  obtain ⟨h0, h1, h2⟩ := cntN_vals
  show cntN 0 * (cntN 1 * (cntN 2 * 1)) = 2661120
  rw [h0, h1, h2]

/-- **Chain facts** for `Gp`: cover, base, order. -/
theorem chain :
    (∀ i < 3, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
      ∃ k < tdat.cnt i, (∀ j < i, app (tdat.tau Gp i k) j = j) ∧
        app (tdat.tau Gp i k) i = app x i) ∧
    (∀ x ∈ Gp, (∀ j < 3, app x j = j) → x = 1) ∧
    Nat.card Gp = prodC tdat.cnt 0 3 :=
  trees_chain tdat treeFacts' (by norm_num) fixC' posN posC'
    (by rw [prodC_tdat]; exact card_Gp_le)

theorem card_Gp : Nat.card Gp = 2661120 := by
  rw [(chain).2.2, prodC_tdat]

/-- the node permutations -/
@[expose] noncomputable def tauJ (i k : Nat) : Perm (Fin 1980) := tdat.tauF Gp i k k

theorem tau_facts {i k : Nat} (hi : i < 3) (hk : k < cntN i) :
    tauJ i k ∈ Gp ∧ (∀ p < 1980, tdat.tev i k p = app (tauJ i k) p) ∧
      (∀ p < 1980, tdat.tinv i k p = app (tauJ i k)⁻¹ p) :=
  tdat.tauF_mem treeFacts' hi k k hk le_rfl

theorem transvJ : TransvData Gp 3 tdat.cnt tauJ where
  mem := fun i hi k hk => (tau_facts hi hk).1
  fix := fun i hi k hk j hj => by
    have := (tau_facts hi hk).2.1 j (by omega)
    rw [← this]
    exact fixC' i hi k hk j hj
  inj := fun i hi k hk k' hk' h => by
    have e1 := (tau_facts hi hk).2.1 i (by omega)
    have e2 := (tau_facts hi hk').2.1 i (by omega)
    have h' : tdat.tev i k i = tdat.tev i k' i := by rw [e1, e2]; exact h
    rw [← posC' i hi k hk, ← posC' i hi k' hk', h']

theorem hle_J : Nat.card Gp ≤ prodC tdat.cnt 0 3 := by rw [prodC_tdat]; exact card_Gp_le

theorem chainJ :
    (∀ i < 3, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
      ∃ k < tdat.cnt i, (∀ j < i, app (tauJ i k) j = j) ∧ app (tauJ i k) i = app x i) ∧
    (∀ x ∈ Gp, (∀ j < 3, app x j = j) → x = 1) :=
  ⟨cover_of_decomp transvJ (by norm_num) hle_J, base_of_decomp transvJ (by norm_num) hle_J⟩

end CFSG.LeanEval.Ore.J4C
