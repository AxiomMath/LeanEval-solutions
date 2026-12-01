module

public import LeanEval.Ore.Lie.PSU.Small2.Stubs

/-!
# Small-`q` PSU, piece A: `even_isCommIn'`, `odd_isCommIn'`

Every nonscalar element of `SU_n(σ)` (antidiagonal model) is a commutator, from the cell adjustment (C1),
the per-`l` Levi data and the `q = 2` unitary transvection lemma (C3).
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3 CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

/-- pointwise version of `isCommIn_of_cell` (one element, one Levi element). -/
theorem isCommIn_of_cell_pt {G : Type*} [Group G] (H R R' : Subgroup G) [Finite R] [Finite R']
    (hR : R ≤ H) (hR' : R' ≤ H) (g c x z lam : G) (hg : g ∈ H) (hc : c ∈ H) (hx : x ∈ R)
    (hz : z ∈ R') (hcg : c * g * c⁻¹ = x * lam * z) (hlev : LeviFactor H R R' lam) :
    IsCommIn H g := by
  obtain ⟨h, hh, k, hk, hN, hC, hkl, hN', hC'⟩ := hlev.exists_hk
  have c1 := conj_surj_abstract R h hN hC
  have c2 := conj_surj_abstract R' (h⁻¹ * lam) hN' hC'
  have key := levi_eg H R R' hR hR' h lam k hh hk hN hkl
    (fun y hy => by
      obtain ⟨A, hA, e⟩ := c1 y hy; exact ⟨A, hA, e⟩)
    (fun y hy => by
      obtain ⟨A, hA, e⟩ := c2 y hy; exact ⟨A, hA, e⟩) x hx z hz
  have : g = c⁻¹ * (x * lam * z) * c := by rw [← hcg]; group
  rw [this]
  simpa using key.conj (H.inv_mem hc)

theorem even_isCommIn' {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) (hS : LeviFactorEven' q σ m)
    (g : GL (Fin (m + m)) K) (hg : g ∈ SUn σ (m + m))
    (hnc : ∀ a : K, (g : Matrix (Fin (m + m)) (Fin (m + m)) K) ≠ a • 1) :
    IsCommIn (SUn σ (m + m)) g := by
  rcases cell_adjust_even hσq hσ hK hq hm g hg hnc with
    ⟨c, hc, x, hx, z, hz, l, hdet, hlnc, hcg⟩ | ⟨hq2, hr⟩
  · exact isCommIn_of_cell_pt (SUn σ (m + m)) (radU σ m) (radV σ m) (radU_le_SUn hσ)
      (radV_le_SUn hσ) g c x z _ hg hc hx hz hcg (hS l hdet hlnc)
  · exact unitary_transvection_comm hσq hσ hK hq2 (by omega) g hg hr

theorem odd_isCommIn' {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) (hS : LeviFactorOdd' q σ m)
    (g : GL (Fin (m + 1 + m)) K) (hg : g ∈ SUn σ (m + 1 + m))
    (hnc : ∀ a : K, (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) ≠ a • 1) :
    IsCommIn (SUn σ (m + 1 + m)) g := by
  rcases cell_adjust_odd_pf hσq hσ hK hq hm g hg hnc with
    ⟨c, hc, x, hx, z, hz, l, hdet, hlnc, hcg⟩ | ⟨hq2, hr⟩
  · exact isCommIn_of_cell_pt (SUn σ (m + 1 + m)) (radUO σ m) (radVO σ m) radUO_le_SUn
      radVO_le_SUn g c x z _ hg hc hx hz hcg (hS l hdet hlnc)
  · exact unitary_transvection_comm hσq hσ hK hq2 (by omega) g hg hr

end CFSG.LeanEval.Ore.SUn.Cell
