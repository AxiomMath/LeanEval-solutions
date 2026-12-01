module

public import LeanEval.Ore.Sporadic.Fi22b.AdjAll

/-!
# Fi22: `G`-invariance of the orbital graph `ADJrow`
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Certificates CFSG.Monster.B.Fischer CFSG.KS CFSG.KS.Raw CFSG.KC.Enum
  CertificateChecks.KernelSpor

theorem row_fact (p : ℕ) (hp : p < 3510) :
    ∃ τ ∈ fi22P, app τ (bpL 0) = p ∧
      PR (Fi22PC.TRI (roff 3510 (3510 * 12) (Fi22PC.LR 0) +
        rpos 12 (mask 12) (3510 * 12) (Fi22PC.LR 0) p)) τ⁻¹ ∧
      ∀ q < 3510, adjb ADJrow p q = (tlab LTf 1 (app τ⁻¹ q) == cNb) := by
  have h := adjRowOK_all p hp
  unfold adjRowOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hk, hpt⟩, hq⟩ := h
  obtain ⟨τ, hτ, -, h2, -, hτi⟩ := tree_fact 0 (by norm_num) _ hk
  refine ⟨τ, hτ, ?_, h2, fun q hq' => ?_⟩
  · rw [hτi, hpt]
  · rw [hq q hq', dg_pr h2 hq']

theorem adj_inv_fi22 : ∀ s ∈ fi22P, ∀ p q, p < 3510 → q < 3510 →
    adjb ADJrow (app s p) (app s q) = adjb ADJrow p q := by
  intro s hs p q hp hq
  obtain ⟨τ, hτ, hτp, -, hrow⟩ := row_fact p hp
  obtain ⟨τ', hτ', hτp', -, hrow'⟩ := row_fact (app s p) (app_lt s hp)
  set u : P := τ'⁻¹ * s * τ with hu
  have huG : u ∈ fi22P := by
    have := fi22P.mul_mem (fi22P.mul_mem (fi22P.inv_mem hτ') hs) hτ
    exact this
  have hfix : ∀ m < 1, app u (bpL m) = bpL m := by
    intro m hm
    obtain rfl : m = 0 := by omega
    rw [hu, app_mul, app_mul, hτp, ← hτp', app_inv_app]
  have hl := tlab_inv_fi22 1 le_rfl (by norm_num) u huG hfix (app τ⁻¹ q) (app_lt _ hq)
  have e : app u (app τ⁻¹ q) = app τ'⁻¹ (app s q) := by
    rw [hu, app_mul, app_mul, app_app_inv]
  rw [e] at hl
  rw [hrow' (app s q) (app_lt s hq), hrow q hq, hl]

end CFSG.LeanEval.Ore.Fi22S
