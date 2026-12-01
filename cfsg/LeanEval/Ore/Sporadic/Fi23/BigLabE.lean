module

public import LeanEval.Ore.Sporadic.Fi23.BigLabD

/-!
# Fi23 × CertKitBig: `labC = labS`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi23 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.Perm.Native CFSG.KD.Fi23K CFSG.KC.Fi23K CFSG.Sporadic.Fi23.Native CFSG.KS.PEnum

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The level-0 transversal count is `31671`. -/
theorem CNT_zero : CNT 0 = 31671 := by decide +kernel

/-- every point lies in tree 0 -/
theorem PTS_surj : ∀ p < 31671, ∃ k < CNT 0, r32 (PTSJ 0) k = p := by
  have hs := tree_shape (i := 0) (by norm_num)
  let f : Fin 31671 → Fin 31671 := fun k =>
    ⟨r32 (PTSJ 0) k, (hs.2.2 k (by rw [CNT_zero]; exact k.2)).1⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : r32 (PTSJ 0) a = r32 (PTSJ 0) b := congrArg Fin.val hab
    have ha := (hs.2.2 a (by rw [CNT_zero]; exact a.2)).2
    have hb := (hs.2.2 b (by rw [CNT_zero]; exact b.2)).2
    apply Fin.ext
    rw [← ha, ← hb, h1]
  intro p hp
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective hinj ⟨p, hp⟩
  exact ⟨k, by rw [CNT_zero]; exact k.2, congrArg Fin.val hk⟩

/-- The index action of `g⁻¹` is a right inverse of that of `g` on indices below `31671`. -/
theorem idx_idx_inv (g : J) {q : ℕ} (hq : q < 31671) : idx 31671 g (idx 31671 g⁻¹ q) = q := by
  have h1 : idx 31671 g⁻¹ q < 31671 := idx_lt _ hq
  have h2 : (⟨idx 31671 g⁻¹ q, h1⟩ : Fin 31671) = g⁻¹ • (⟨q, hq⟩ : Fin 31671) :=
    Fin.ext (idx_of_lt g⁻¹ hq)
  rw [idx_of_lt g h1, h2, smul_inv_smul]

/-- The computed label `labC` agrees with the semantic label `labS` on indices below `31671`. -/
theorem labC_eq {p q : ℕ} (hp : p < 31671) (hq : q < 31671) : labC p q = labS p q := by
  obtain ⟨k, hk, hkp⟩ := PTS_surj p hp
  have hs := tree_shape (i := 0) (by norm_num)
  have hPOS : r32 (POSJ 0) p = k := by
    rw [← hkp]; exact (hs.2.2 k hk).2
  set τ := tauG 0 k with hτ
  have hbase : idx 31671 τ 0 = p := by rw [← hkp]; exact tauG_base (by norm_num) hk
  have hinvq : tinv 0 k q = idx 31671 τ⁻¹ q := by
    unfold tinv
    rw [tinvF_eq (by norm_num) k k hk le_rfl q hq]
    rw [tauP_eq, ← map_inv]
    simp only [app, hq, dif_pos]
    exact ρ_val τ⁻¹ q hq
  set r := tinv 0 k q with hrdef
  have hr : r < 31671 := by rw [hinvq]; exact idx_lt _ hq
  have hq' : idx 31671 τ r = q := by rw [hinvq]; exact idx_idx_inv τ hq
  have h0 : (0 : ℕ) < 31671 := by norm_num
  have hcp : conjPt p = τ * conjPt 0 * τ⁻¹ := by rw [← hbase]; exact (conjPt_idx' τ h0).symm
  have hcq : conjPt q = τ * conjPt r * τ⁻¹ := by rw [← hq']; exact (conjPt_idx' τ hr).symm
  unfold labC labS
  rw [hPOS, ← hrdef]
  have e1 : (p = q) ↔ (r = 0) := by
    constructor
    · intro h
      apply idx_injective τ hr h0
      rw [hq', hbase, h]
    · intro h
      rw [← hbase, ← hq', h]
  have e2 : (conjPt p * conjPt q = conjPt q * conjPt p) ↔ (dEv r = r) := by
    rw [hcp, hcq, conjPt_zero, conj_comm_iff' τ]
    rw [dEv_eq r hr]
    constructor
    · intro h
      have : d * conjPt r * d⁻¹ = conjPt r := by
        calc d * conjPt r * d⁻¹ = conjPt r * d * d⁻¹ := by rw [← h]
          _ = conjPt r := by group
      exact (idx_eq_iff hr hr).2 this
    · intro h
      have := (idx_eq_iff hr hr).1 h
      calc d * conjPt r = d * conjPt r * d⁻¹ * d := by group
        _ = conjPt r * d := by rw [this]
  simp only [e1, e2]

end CFSG.LeanEval.Ore.Fi23S
