module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.VV
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.Res
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.N3

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- `repair_C`, `A - 1` of rank 1, `A` non-scalar, at the exceptional `(q,n) ∈ {(2,3),(2,4),(2,5),(3,3)}`.
Cases: `C = γ v vᵀ` (up-move to `A = 1`, `ctrans_vv`); `ker C ⊄ K u` (option K); otherwise `ctrans_res`. -/
theorem repair_C_trans (hn : 3 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData0 g C B A) (hC : C ≠ 0)
    (hex : (Nat.card K = 2 ∧ n ≤ 5) ∨ (Nat.card K = 3 ∧ n = 3))
    (hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1)
    (hr : ∃ u v : Fin n → K, vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) - 1) : SiegelCell n K g := by
  obtain ⟨u, v, hr⟩ := hr
  have hn3 : Nat.card K = 3 → n = 3 := by
    intro h; rcases hex with ⟨h', -⟩ | ⟨-, h'⟩
    · omega
    · exact h'
  have hv : v ≠ 0 := by
    rintro rfl; apply hA 1; rw [one_smul]; simp at hr; exact (sub_eq_zero.1 hr.symm)
  have hu : u ≠ 0 := by
    rintro rfl; apply hA 1; rw [one_smul]; simp at hr; exact (sub_eq_zero.1 hr.symm)
  by_cases hvv : ∃ γ : K, C = γ • vecMulVec v v
  · obtain ⟨γ, hγ⟩ := hvv
    exact ctrans_vv hn g hg hgZ h2 h3 C B A hD hC (by rcases hex with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]) u v hr γ hγ
  · have hrng : ∃ ζ : Fin n → K, Mn v (C *ᵥ ζ) := by
      by_contra hno
      push Not at hno
      exact hvv (eq_vv_of_range hD.1 hv hno)
    by_cases hk : ∃ w : Fin n → K, C *ᵥ w = 0 ∧ Mn u w
    · obtain ⟨w, hw, huw⟩ := hk
      obtain ⟨ζ, hζ⟩ := hrng
      exact ctrans_optK hn3 g hg C B A hD u v hr w ζ hw huw hζ
    · push Not at hk
      by_cases h3' : n = 3
      · subst h3'
        have hex' : Nat.card K = 2 ∨ Nat.card K = 3 := by
          rcases hex with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
        exact ctrans_three g hg hex' C B A hD u v hu hv hr hvv
      · exact ctrans_res (by omega) g hg hgZ h2 h3 C B A hD hC hex u v hu hv hr hk hrng

end CFSG.LeanEval.Ore
