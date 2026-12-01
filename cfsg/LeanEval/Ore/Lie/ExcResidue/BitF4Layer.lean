module

public import LeanEval.Ore.Lie.ExcResidue.BitLevels2
public import LeanEval.Ore.Lie.ExcResidue.BitBase

/-!
# Layer decomposition of `Sp m` (general `τ`, `s = 1`)

* `sp_coord_fun`: function-coordinate version of `sp_coord`.
* `sp_layer`, `sp_layer_left`: peeling one height-`n` layer product from `U ∈ Sp n`.
* `sp_layers3`: `U = P₀ P₁ P₂ V` with `P_i` layer products at heights `m, m+1, m+2`, `V ∈ Sp (m+3)`.
* `layers3_coord`: a nonzero gap-`m` entry of `U` gives a nonzero coordinate of `P₀`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Chevalley.EvenOddRadical CFSG.LeanEval.Ore.Chev CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcSmall.Fpf

variable {τ : Tag} {K : Type} [Field K]

/-- (1) Function-coordinate version of `sp_coord`: the shift-`n` entries of `U ∈ Sp n` are
`c(δ) * entE δ` for a function `c` of the root, supported on roots of height `n`. -/
theorem sp_coord_fun {n : ℕ} (hn : 1 ≤ n) : ∀ U ∈ Sp τ K 1 n, U ∈ lev τ K 1 n ∧
    ∃ c : (Fin τ.rank → ℤ) → K,
      (∀ δ, c δ ≠ 0 → IsRoot τ δ ∧ height δ = n) ∧
      ∀ a b : Label τ, wl τ 1 a = wl τ 1 b + n →
        ent U a b = c (labelWt τ a - labelWt τ b) * entE τ K (labelWt τ a - labelWt τ b) a b := by
  classical
  refine rootSpan_ind _ ⟨one_mem _, 0, fun δ h => absurd rfl h, fun a b hab => ?_⟩ ?_ ?_ ?_
  · simp [ent_one_of_ne (ne_of_wl hn hab)]
  · rintro U V ⟨hU, c1, r1, e1⟩ ⟨hV, c2, r2, e2⟩
    refine ⟨mul_mem hU hV, fun δ => c1 δ + c2 δ, fun δ hδ => ?_, fun a b hab => ?_⟩
    · have hδ' : c1 δ + c2 δ ≠ 0 := hδ
      by_cases h1 : c1 δ = 0
      · exact r2 δ (fun h2 => hδ' (by rw [h1, h2]; ring))
      · exact r1 δ h1
    · rw [ent_mul hn hU hV hab, e1 a b hab, e2 a b hab]; ring
  · rintro U ⟨hU, c1, r1, e1⟩
    refine ⟨inv_mem hU, fun δ => - c1 δ, fun δ hδ => r1 δ (neg_ne_zero.1 hδ), fun a b hab => ?_⟩
    rw [ent_inv hn hU hab, e1 a b hab]; ring
  · rintro γ ⟨hγ, hφ⟩ c
    have hmem := pinnedX_mem_lev (s := 1) n hγ hφ c
    rw [phiS_one] at hφ
    have hn' : (n : ℤ) ≤ height γ := by exact_mod_cast hφ
    rcases hn'.eq_or_lt with heq | hlt
    · refine ⟨hmem, fun δ => if δ = γ then c else 0, fun δ hδ => ?_, fun a b hab => ?_⟩
      · by_cases h : δ = γ
        · subst h; exact ⟨hγ, heq.symm⟩
        · simp [h] at hδ
      · have hφm : phiS τ 1 γ = n := by rw [phiS_one, ← heq]; simp
        rw [ent_pinnedX_eq n hn hγ hφm c hab]
        show c * entE τ K γ a b = (if labelWt τ a - labelWt τ b = γ then c else 0) *
          entE τ K (labelWt τ a - labelWt τ b) a b
        by_cases hδγ : labelWt τ a - labelWt τ b = γ
        · rw [if_pos hδγ, hδγ]
        · rw [if_neg hδγ, zero_mul]
          by_contra hne
          have hE : entE τ K γ a b ≠ 0 := right_ne_zero_of_mul hne
          have hsup := entE_support hγ hE
          exact hδγ (by rw [hsup]; abel)
    · refine ⟨hmem, fun _ => 0, fun δ h => absurd rfl h, fun a b hab => ?_⟩
      have hgt : ((n + 1 : ℕ) : ℝ) ≤ phiS τ 1 γ := by
        rw [phiS_one]; push_cast; exact_mod_cast hlt
      have h0 := ent_pinnedX_gt (s := 1) n hγ hgt c (by rw [hab]; push_cast; linarith)
        (ne_of_wl hn hab)
      rw [h0]; ring

/-- the layer hypotheses give a membership condition for `prodE` -/
theorem layer_hl {n : ℕ} {L : List (Fin τ.rank → ℤ)}
    (hL : ∀ α, α ∈ L ↔ IsRoot τ α ∧ height α = n) :
    ∀ α ∈ L, IsRoot τ α ∧ (n : ℝ) ≤ phiS τ 1 α := by
  intro α hα
  obtain ⟨h1, h2⟩ := (hL α).1 hα
  refine ⟨h1, ?_⟩
  rw [phiS_one, h2]; simp

/-- Entry vanishing for the difference of `U` and its layer product (shared by the two forms). -/
theorem layer_gap_zero {n : ℕ} (hn : 1 ≤ n) {L : List (Fin τ.rank → ℤ)} (hnd : L.Nodup)
    (hL : ∀ α, α ∈ L ↔ IsRoot τ α ∧ height α = n) {U : ModGL τ K} (hU : U ∈ Sp τ K 1 n) :
    ∃ c : (Fin τ.rank → ℤ) → K, ∀ a b : Label τ, wl τ 1 a = wl τ 1 b + n →
      ent U a b = ent (prodE τ K L c) a b := by
  obtain ⟨-, c, hc, he⟩ := sp_coord_fun hn U hU
  refine ⟨c, fun a b hab => ?_⟩
  rw [he a b hab, ent_prodE hn L hnd (layer_hl hL) c hab]
  set δ := labelWt τ a - labelWt τ b
  by_cases hδ : δ ∈ L
  · rw [if_pos hδ]
  · rw [if_neg hδ]
    by_cases h0 : c δ = 0
    · rw [h0]
    · exact absurd ((hL δ).2 (hc δ h0)) hδ

/-- (2) Peeling one layer, right form: `U * (prodE L c)⁻¹ ∈ Sp (n+1)`. -/
theorem sp_layer {n : ℕ} (hn : 1 ≤ n) {L : List (Fin τ.rank → ℤ)} (hnd : L.Nodup)
    (hL : ∀ α, α ∈ L ↔ IsRoot τ α ∧ height α = n) {U : ModGL τ K} (hU : U ∈ Sp τ K 1 n) :
    ∃ c : (Fin τ.rank → ℤ) → K, U * (prodE τ K L c)⁻¹ ∈ Sp τ K 1 (n + 1) := by
  obtain ⟨c, hc⟩ := layer_gap_zero hn hnd hL hU
  refine ⟨c, ?_⟩
  have hP : prodE τ K L c ∈ Sp τ K 1 n := prodE_mem_Sp n L (layer_hl hL) c
  have hV : U * (prodE τ K L c)⁻¹ ∈ Sp τ K 1 n := mul_mem hU (inv_mem hP)
  refine sp_succ hn hV (labelRaises_succ_of_nowit hn (Sp_le_lev n hV) ?_)
  intro a b hab
  rw [ent_mul hn (Sp_le_lev n hU) (Sp_le_lev n (inv_mem hP)) hab,
    ent_inv hn (Sp_le_lev n hP) hab, hc a b hab]
  ring

/-- (2') Peeling one layer, left form: `(prodE L c)⁻¹ * U ∈ Sp (n+1)`. -/
theorem sp_layer_left {n : ℕ} (hn : 1 ≤ n) {L : List (Fin τ.rank → ℤ)} (hnd : L.Nodup)
    (hL : ∀ α, α ∈ L ↔ IsRoot τ α ∧ height α = n) {U : ModGL τ K} (hU : U ∈ Sp τ K 1 n) :
    ∃ c : (Fin τ.rank → ℤ) → K, (prodE τ K L c)⁻¹ * U ∈ Sp τ K 1 (n + 1) := by
  obtain ⟨c, hc⟩ := layer_gap_zero hn hnd hL hU
  refine ⟨c, ?_⟩
  have hP : prodE τ K L c ∈ Sp τ K 1 n := prodE_mem_Sp n L (layer_hl hL) c
  have hV : (prodE τ K L c)⁻¹ * U ∈ Sp τ K 1 n := mul_mem (inv_mem hP) hU
  refine sp_succ hn hV (labelRaises_succ_of_nowit hn (Sp_le_lev n hV) ?_)
  intro a b hab
  rw [ent_mul hn (Sp_le_lev n (inv_mem hP)) (Sp_le_lev n hU) hab,
    ent_inv hn (Sp_le_lev n hP) hab, hc a b hab]
  ring

/-- (3) Three layers: `U = P₀ P₁ P₂ V`, `V ∈ Sp (m+3)`. -/
theorem sp_layers3 {m : ℕ} (hm : 1 ≤ m) {L0 L1 L2 : List (Fin τ.rank → ℤ)}
    (hnd0 : L0.Nodup) (hnd1 : L1.Nodup) (hnd2 : L2.Nodup)
    (hL0 : ∀ α, α ∈ L0 ↔ IsRoot τ α ∧ height α = m)
    (hL1 : ∀ α, α ∈ L1 ↔ IsRoot τ α ∧ height α = (m + 1 : ℕ))
    (hL2 : ∀ α, α ∈ L2 ↔ IsRoot τ α ∧ height α = (m + 2 : ℕ))
    {U : ModGL τ K} (hU : U ∈ Sp τ K 1 m) :
    ∃ c0 c1 c2 : (Fin τ.rank → ℤ) → K, ∃ V ∈ Sp τ K 1 (m + 3),
      U = prodE τ K L0 c0 * prodE τ K L1 c1 * prodE τ K L2 c2 * V := by
  obtain ⟨c0, h0⟩ := sp_layer_left hm hnd0 hL0 hU
  obtain ⟨c1, h1⟩ := sp_layer_left (Nat.le_succ_of_le hm) hnd1 hL1 h0
  obtain ⟨c2, h2⟩ := sp_layer_left (by omega) hnd2 hL2 h1
  refine ⟨c0, c1, c2, (prodE τ K L2 c2)⁻¹ * ((prodE τ K L1 c1)⁻¹ * ((prodE τ K L0 c0)⁻¹ * U)), h2, ?_⟩
  group

/-- (4) The level-`m` coordinate. -/
theorem layer_coord {m : ℕ} (hm : 1 ≤ m) {L0 : List (Fin τ.rank → ℤ)} (hnd0 : L0.Nodup)
    (hL0 : ∀ α, α ∈ L0 ↔ IsRoot τ α ∧ height α = m) (c0 : (Fin τ.rank → ℤ) → K)
    {W : ModGL τ K} (hW : W ∈ lev τ K 1 (m + 1)) {a b : Label τ}
    (hab : wl τ 1 a = wl τ 1 b + m) (hne : ent (prodE τ K L0 c0 * W) a b ≠ 0) :
    ∃ α ∈ L0, c0 α ≠ 0 := by
  have hP : prodE τ K L0 c0 ∈ lev τ K 1 m := prodE_mem_lev m L0 (layer_hl hL0) c0
  have hW' : W ∈ lev τ K 1 m := lev_mono (Nat.le_succ m) hW
  have hWz : ent W a b = 0 := by
    refine lev_ent_zero hW ?_ (ne_of_wl hm hab)
    rw [hab]; push_cast; linarith
  rw [ent_mul hm hP hW' hab, hWz, add_zero, ent_prodE hm L0 hnd0 (layer_hl hL0) c0 hab] at hne
  set δ := labelWt τ a - labelWt τ b
  by_cases hδ : δ ∈ L0
  · rw [if_pos hδ] at hne
    exact ⟨δ, hδ, left_ne_zero_of_mul hne⟩
  · rw [if_neg hδ] at hne
    exact absurd (by ring) hne

/-- (4') for the three-layer decomposition. -/
theorem layers3_coord {m : ℕ} (hm : 1 ≤ m) {L0 L1 L2 : List (Fin τ.rank → ℤ)}
    (hnd0 : L0.Nodup)
    (hL0 : ∀ α, α ∈ L0 ↔ IsRoot τ α ∧ height α = m)
    (hL1 : ∀ α, α ∈ L1 ↔ IsRoot τ α ∧ height α = (m + 1 : ℕ))
    (hL2 : ∀ α, α ∈ L2 ↔ IsRoot τ α ∧ height α = (m + 2 : ℕ))
    {c0 c1 c2 : (Fin τ.rank → ℤ) → K} {V : ModGL τ K} (hV : V ∈ Sp τ K 1 (m + 3))
    {a b : Label τ} (hab : wl τ 1 a = wl τ 1 b + m)
    (hne : ent (prodE τ K L0 c0 * prodE τ K L1 c1 * prodE τ K L2 c2 * V) a b ≠ 0) :
    ∃ α ∈ L0, c0 α ≠ 0 := by
  refine layer_coord hm hnd0 hL0 c0 (W := prodE τ K L1 c1 * prodE τ K L2 c2 * V) ?_ hab ?_
  · have h1 : prodE τ K L1 c1 ∈ lev τ K 1 (m + 1) := prodE_mem_lev (m + 1) L1 (layer_hl hL1) c1
    have h2 : prodE τ K L2 c2 ∈ lev τ K 1 (m + 1) :=
      lev_mono (Nat.le_succ (m + 1)) (prodE_mem_lev (m + 2) L2 (layer_hl hL2) c2)
    have h3 : V ∈ lev τ K 1 (m + 1) := lev_mono (by omega) (Sp_le_lev (m + 3) hV)
    exact mul_mem (mul_mem h1 h2) h3
  · simpa [mul_assoc] using hne

end CFSG.LeanEval.Ore.ExcResidue
