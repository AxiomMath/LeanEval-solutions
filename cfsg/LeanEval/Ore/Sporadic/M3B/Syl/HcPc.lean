module

public import LeanEval.Ore.Sporadic.M3B.Syl.HcRel
public import LeanEval.Ore.Sporadic.M3B.Syl.HcTree
public import LeanEval.Ore.Sporadic.M3B.OrderA.UbFinal

/-!
# M-3B P9 (Sylow-2 data): the explicit Sylow 2-subgroup `T̄ = pcT gT 14 0` of `R = ρ(H0)`
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

theorem hwK : ∀ w ∈ wlK, ∀ c ∈ w, c / 2 < 14 := by decide +kernel
theorem wlK_len : wlK.length = 4 := by decide +kernel

theorem hletK : ∀ l < wlK.length, letMK.getD l 0 = cM 128
    ((nextG gT wlK l : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  intro l hl
  have h := pk_next (D := 128) (p := 3) (d := 12) (by norm_num) (by norm_num) gT 14 letMT invMT
    (fun l hl => (hletT l hl).1) (fun l hl => (hletT l hl).2) wlK hwK
  have e1 : (wlK.map fun w => (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letMT invMT w).1)
      = letMK := by
    show _ = liK.map Prod.fst
    rw [← liK_eq, List.map_map]; rfl
  rw [e1] at h
  exact h.1 l hl

theorem pcT_eq_Kof : Kof gT 14 = pcT gT 14 0 := by
  unfold Kof pcT
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩; exact ⟨l, Nat.zero_le _, hl, rfl⟩
  · rintro ⟨l, -, hl, rfl⟩; exact ⟨l, hl, rfl⟩

theorem Tbar_card_ge : 16384 ≤ Nat.card (pcT gT 14 0) := by
  have h := level_lb (D := 128) (p := 3) (d := 12) (by norm_num) (by norm_num)
    (Kof (nextG gT wlK) wlK.length) ⊥ bot_le wlK.length (nextG gT wlK)
    (fun l hl => Subgroup.subset_closure ⟨l, hl, rfl⟩) letMK hletK vT
    (by intro σ hσ; rw [Subgroup.mem_bot] at hσ; subst hσ; simp) [(16383, XT, none)]
    (by rw [wlK_len]; exact runT)
  have h2 : Kof (nextG gT wlK) wlK.length ≤ pcT gT 14 0 := by
    rw [← pcT_eq_Kof]; exact nextG_mem gT 14 wlK hwK
  have h3 := Subgroup.card_le_of_le h2
  simp at h
  omega

theorem nfr_mem (c : ℕ → GL (Fin 12) (ZMod 3)) (n : ℕ) :
    ∀ d k, k + d ≤ n → ∀ v, nfr c d k v ∈ pcT c n k
  | 0, k, _, v => by simp only [nfr]; exact Subgroup.one_mem _
  | d + 1, k, h, v => by
    simp only [nfr]
    refine Subgroup.mul_mem _ ?_ ?_
    · exact Subgroup.pow_mem _ (pcT_self_mem c n k k le_rfl (by omega)) _
    · exact pcT_anti c n k (nfr_mem c n d (k + 1) (by omega) (v / 2))

theorem Tbar_card_le : Nat.card (pcT gT 14 0) ≤ 16384 := by
  have hnf := pcT_nf gT 14 pc_h1 pc_h2 14 0 (by norm_num)
  let f : Fin (2 ^ 14) → pcT gT 14 0 := fun v => ⟨nfr gT 14 0 v, nfr_mem gT 14 14 0 (by norm_num) v⟩
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨v, hv, hx⟩ := hnf x.1 x.2
    exact ⟨⟨v, hv⟩, Subtype.ext hx.symm⟩
  have := Nat.card_le_card_of_surjective f hf
  simpa using this

theorem Tbar_card : Nat.card (pcT gT 14 0) = 2 ^ 14 :=
  le_antisymm Tbar_card_le Tbar_card_ge

end CFSG.LeanEval.Ore.M3B
